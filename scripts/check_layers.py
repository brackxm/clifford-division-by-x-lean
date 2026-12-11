#!/usr/bin/env python3
# Copyright (c) 2026 Michael Brackx. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Michael Brackx
"""Check the folder layering of `DivisionByX/`: each folder imports only from itself and the
folders before it. Runs from any directory."""
import glob, os, re, sys

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean'))

LAYERS = ['Kernel', 'Tempered', 'Uniqueness', 'Powers', 'Existence', 'Sources', 'Signum',
          'DimensionOne']
bad = []
for f in sorted(glob.glob('DivisionByX/*/**/*.lean', recursive=True)):
    me = LAYERS.index(f.split('/')[1])
    text = open(f, encoding='utf-8').read()
    for dep in re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?DivisionByX\.(\w+)\.',
                          text, re.M):
        if LAYERS.index(dep) > me:
            bad.append(f'{f} imports DivisionByX.{dep}')
print('\n'.join(bad) if bad else 'layering ok')
sys.exit(1 if bad else 0)
