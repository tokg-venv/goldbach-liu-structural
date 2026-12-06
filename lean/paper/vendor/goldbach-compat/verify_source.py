"""Verify the compatibility copy against the pinned support checkout."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
upstream = root / 'upstream'
commit = subprocess.check_output(['git', '-C', upstream, 'rev-parse', 'HEAD'], text=True).strip()
if commit != '24490c2ab7787238f816d771c9176411dcbda503':
    raise SystemExit('Unexpected Goldbach support commit')
module = Path('PrimeNumberTheoremAnd/Wiener.lean')
original = (upstream / module).read_text(encoding='utf-8')
if sha256(original.encode()).hexdigest() != '25dcfed4f18fce6d9f9951c9dd6af09097fdd108429e586a1dd9abbff82d10e7':
    raise SystemExit('Unexpected Wiener source digest')
renamed = re.sub(r'\bnabla\b', 'wienerForwardDifference', original)
if (root / module).read_text(encoding='utf-8') != renamed:
    raise SystemExit('Compatibility copy differs beyond the declared rename')
print('Verified the pinned Wiener source and its finite-difference rename.')
