#!/usr/bin/env python3
"""Remove the last declaration whose name is given, together with its docstring,
any `open ... in` line immediately preceding it, and nothing else.

Written because three rounds in a row left a dangling `open MeasureTheory in` before
`end BandCollapse`, which surfaces as the confusing error
`Unexpected name BandCollapse after end`.
"""
import sys

def trim(path, name):
    lines = open(path, encoding='utf-8').read().split('\n')
    idx = None
    for i, l in enumerate(lines):
        if ('theorem ' + name) in l or ('lemma ' + name) in l or ('def ' + name) in l:
            idx = i
    if idx is None:
        print('not found:', name)
        return
    start = idx
    # walk back over the docstring
    j = idx - 1
    while j >= 0 and lines[j].strip() == '':
        j -= 1
    if j >= 0 and lines[j].strip().endswith('-/'):
        k = j
        while k >= 0 and '/--' not in lines[k]:
            k -= 1
        start = k
    # walk back further over `open ... in` and blank lines
    while start - 1 >= 0 and (lines[start-1].strip().startswith('open ') and lines[start-1].strip().endswith(' in')):
        start -= 1
    while start - 1 >= 0 and lines[start-1].strip() == '':
        start -= 1
    # end of the declaration: next top-level line starting with 'theorem|lemma|def|/-|open' or 'end'
    end = idx + 1
    while end < len(lines):
        t = lines[end].strip()
        if t.startswith('theorem ') or t.startswith('lemma ') or t.startswith('noncomputable def') or t.startswith('def ') or t.startswith('/--') or t.startswith('end ') or (t.startswith('open ') and t.endswith(' in')):
            break
        end += 1
    out = lines[:start] + lines[end:]
    open(path, 'w', encoding='utf-8').write('\n'.join(out))
    print('trimmed', name, 'lines', start, '-', end)

if __name__ == '__main__':
    trim(sys.argv[1], sys.argv[2])
