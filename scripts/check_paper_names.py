#!/usr/bin/env python3
# Copyright (c) 2026 Michael Brackx. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Michael Brackx
"""Check that the Lean names the manuscript cites are exactly the restatements.

Runs from any directory, after `lake build`: collects the `\\leanm{...}` arguments of
`../paper/division-by-x.tex` that are declaration names (not file paths), requires them to be
exactly the theorems of `DivisionByX.lean` (none missing from the paper, none extra), and
`#check`s each as `DivisionByX.<name>` with `lake env lean`. Also `#check`s every fully qualified
name (`DivisionByX.…`, `CliffordAnalysis.…`, `ClassicalAnalysis.…`) that the docstrings of
`DivisionByX.lean` cite in backticks. Exits nonzero on any error.
"""
import re, subprocess, sys, tempfile, os

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean'))

tex = open(os.path.join('..', 'paper', 'division-by-x.tex'), encoding='utf-8').read()
body = tex[tex.index(r'\begin{document}'):]
names = sorted({n for n in re.findall(r'\\leanm\{([^}]*)\}', body)
                if '/' not in n and not n.endswith('.lean')
                and n not in {'CliffordAnalysis', 'clifford-analysis-lean',
                              'propext', 'Classical.choice', 'Quot.sound'}})
lean = open('DivisionByX.lean', encoding='utf-8').read()
thms = set(re.findall(r'^theorem (\w+)', lean, re.M))
missing, extra = sorted(thms - set(names)), sorted(set(names) - thms)
for n in missing:
    print(f'restatement not cited in the paper: {n}')
for n in extra:
    print(f'cited in the paper, not a restatement: {n}')
cited = sorted({x for d in re.findall(r'/-[-!](.*?)-/', lean, re.S)
                for x in re.findall(r'`([^`]*)`', d)
                if re.fullmatch(r"(?:DivisionByX|CliffordAnalysis|ClassicalAnalysis)(?:\.[\w']+)+",
                                x)})
src = ('import DivisionByX\n' + ''.join(f'#check @DivisionByX.{n}\n' for n in names)
       + ''.join(f'#check @{n}\n' for n in cited))
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
    f.write(src)
r = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
os.unlink(f.name)
errors = [l for l in (r.stdout + r.stderr).splitlines() if ': error' in l]
print(f'{len(names)} names and {len(cited)} docstring citations checked, {len(errors)} errors')
for l in errors:
    print(l)
sys.exit(1 if errors or r.returncode or missing or extra else 0)
