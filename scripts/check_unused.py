#!/usr/bin/env python3
# Copyright (c) 2026 Michael Brackx. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Michael Brackx
"""Filter the candidates of `scripts/check_unused.lean` (read on stdin): a declaration that no proof
term uses is reported unless the code still names it, comments and docstrings stripped (a lemma
proved by `rfl` and used by `simp` leaves no trace in the proof term). Runs from any directory."""
import glob, os, re, sys

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean'))

def strip(s):
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', s)

files = glob.glob('DivisionByX/**/*.lean', recursive=True) + ['DivisionByX.lean']
code = '\n'.join(strip(open(f, encoding='utf-8').read()) for f in files)
bad = []
for line in sys.stdin:
    m = re.match(r'.*unused: (\S+)', line)
    if not m:
        if line.strip():
            bad.append(line.rstrip())
        continue
    full = m.group(1)
    parts = full.split('.')
    # `DivisionByX.foo` is named `foo`; a lemma in a library namespace, `IsScalarD.eulerD`, by
    # its last two components (dot-notation uses are already in the proof terms)
    key = parts[-1] if parts[:-1] == ['DivisionByX'] else '.'.join(parts[-2:])
    # the declaration names `foo` once; `_root_.….IsScalarD.eulerD` does not match `key`
    own = 1 if key == parts[-1] else 0
    if len(re.findall(r"(?<![\w'.])" + re.escape(key) + r"(?![\w'])", code)) <= own:
        bad.append(f'unused: {full}')
print('\n'.join(bad) if bad else 'no unused declarations')
sys.exit(1 if bad else 0)
