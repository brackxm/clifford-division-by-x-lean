#!/usr/bin/env bash
# Copyright (c) 2026 Michael Brackx. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Michael Brackx
#
# Every check of the repository, in order; stops at the first failure. Needs elan/lake and
# python3 >= 3.7; run `lake exe cache get` in lean/ first. Runs from any directory; works in lean/.
set -euo pipefail
cd "$(dirname "$0")/../lean"

step() { printf '\n== %s\n' "$1"; }

step "build"
lake build DivisionByX

step "axioms: only propext, Classical.choice, Quot.sound"
out=$(lake env lean ../scripts/check_axioms.lean 2>&1) || { printf '%s\n' "$out"; exit 1; }
ok_axiom='(propext|Classical.choice|Quot.sound)'
bad=$(printf '%s\n' "$out" |
  grep -v -E "depends on axioms: \[$ok_axiom(, $ok_axiom)*\]$" |
  grep -v "does not depend on any axioms" || true)
if [ -n "$bad" ]; then printf '%s\n' "$bad"; exit 1; fi
count=$(printf '%s\n' "$out" | wc -l | tr -d ' ')
printf '%s declarations\n' "$count"
paper=$(grep -o '([0-9]* declarations,' ../paper/division-by-x.tex | grep -o '[0-9]*' || true)
[ -n "$paper" ] || { echo "no '(N declarations,' in the paper"; exit 1; }
if [ "$count" != "$paper" ]; then echo "the paper says $paper declarations"; exit 1; fi

step "names cited in the paper"
python3 -I ../scripts/check_paper_names.py

step "Mathlib linters"
out=$(lake env lean ../scripts/check_lint.lean 2>&1) || { printf '%s\n' "$out"; exit 1; }
printf '%s\n' "$out" | tail -1
grep -q "All linting checks passed" <<<"$out" || { printf '%s\n' "$out"; exit 1; }

step "duplicate statements"
out=$(lake env lean ../scripts/check_duplicates.lean 2>&1) || { printf '%s\n' "$out"; exit 1; }
if [ -n "$out" ]; then printf '%s\n' "$out"; exit 1; fi
echo "none"

step "imports (lake shake, removals only)"
python3 -I ../scripts/check_shake.py

step "folder layering"
python3 -I ../scripts/check_layers.py

step "unused declarations"
lake env lean ../scripts/check_unused.lean 2>&1 | python3 -I ../scripts/check_unused.py

step "line length (100)"
python3 -I - <<'PY'
import glob, sys
files = ['DivisionByX.lean'] + sorted(glob.glob('DivisionByX/**/*.lean', recursive=True)
                                      + glob.glob('../scripts/*.lean'))
long = [f'{f}:{i}' for f in files
        for i, l in enumerate(open(f, encoding='utf-8').read().split('\n'), 1) if len(l) > 100]
print('\n'.join(long) if long else 'ok')
sys.exit(1 if long else 0)
PY

printf '\nall checks passed\n'
