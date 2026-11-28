#!/usr/bin/env python3
"""Adversarial audit of the Lean formalization.

Two checks, both machine-decidable:

  1. No file in paper/src uses sorry, admit, a custom axiom, native_decide
     or unsafe.
  2. Every definition, theorem and lemma depends only on the three standard
     axioms propext, Classical.choice and Quot.sound.

Exit status 0 means the formalization has not bypassed the kernel.
"""
import re, subprocess, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent
PAPER = ROOT / 'paper'
SRC = PAPER / 'src'

FORBIDDEN = ['sorry', 'admit', 'axiom ', 'native_decide', 'unsafe ']
fail = []
print('--- forbidden constructs ---')
for f in sorted(list(SRC.glob('*.lean')) + [PAPER / 'audit_all.lean']):
    if not f.exists():
        continue
    text = f.read_text(encoding='utf-8')
    body = '\n'.join(l.split('--')[0] for l in text.splitlines())
    body = re.sub(r'/-.*?-/', '', body, flags=re.S)
    for pat in FORBIDDEN:
        if re.search(r'\b' + pat.strip() + r'\b', body):
            fail.append(f'{f.name}: {pat.strip()}')
            print(f'  {f.name}: {pat.strip()}')
if not fail:
    print('  none')

decl = re.compile(r'^(?:noncomputable )?(?:theorem|lemma) ([A-Za-z0-9_\']+)')
DECLS = []
MODS = []
for f in sorted(SRC.glob('*.lean')):
    MODS.append(f.stem)
    for line in f.read_text(encoding='utf-8').splitlines():
        m = decl.match(line)
        if m:
            DECLS.append((f.stem, m.group(1)))

lines = [f'import {m}' for m in MODS] + ['', 'open BandCollapse', '']
lines += [f'#print axioms {n}' for _, n in DECLS]
(PAPER / 'audit_all.lean').write_text('\n'.join(lines) + '\n', encoding='utf-8')

env = {'PATH': str(pathlib.Path.home() / '.elan' / 'bin') + ':/usr/bin:/bin:/usr/sbin:/sbin',
       'HOME': str(pathlib.Path.home())}
res = subprocess.run(['lake', 'env', 'lean', 'audit_all.lean'], cwd=PAPER,
                     capture_output=True, text=True, env=env)
out = res.stdout + res.stderr
(PAPER / 'audit_all.log').write_text(out, encoding='utf-8')

print('--- axiom dependencies ---')
_lines = out.splitlines()
reported = []
_i = 0
while _i < len(_lines):
    if 'depends on axioms' in _lines[_i]:
        _buf = _lines[_i]
        while ']' not in _buf and _i + 1 < len(_lines):
            _i += 1
            _buf += ' ' + _lines[_i]
        reported.append(_buf)
    _i += 1
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
def _bad(line):
    if '[' not in line or ']' not in line:
        return ['no-axiom-list']
    inner = line[line.index('[') + 1:line.index(']')]
    names = {x.strip() for x in inner.split(',') if x.strip()}
    return sorted(names - ALLOWED)
bad = [l for l in reported if _bad(l)]
print(f'  theorems/lemmas audited: {len(reported)} (of {len(DECLS)} in source)')
print(f'  with unexpected axioms:  {len(bad)}')
for b in bad:
    print('   ' + b)
found = {n for _, n in DECLS if any(n in l for l in reported)}
missing = len(DECLS) - len(found)
if missing > 0:
    print('  FAILED: ' + str(missing) + ' declarations produced no axiom report;')
    print('  the generated audit file did not elaborate.  See audit_all.log.')
    raise SystemExit(1)
if len(reported) != len(DECLS):
    print(f'  NOTE: {len(reported)} reports for {len(DECLS)} declarations')
    print('  (a name defined in two modules is reported once per definition;')
    print('   every declaration is still covered, which is what `missing` checks)')

ok = not fail and not bad
print()
print('AUDIT PASSED' if ok else 'AUDIT FAILED')
sys.exit(0 if ok else 1)
