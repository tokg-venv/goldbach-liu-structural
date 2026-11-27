"""s/e/ncore_fix.py -- patch for the p=2 double-removal bug in r/n/ncore.py (NOT my file, shared).

Bug: ll_core._rm_small_primes(w,N) starts ps=[2] unconditionally, so LC.D_N_grid(w, None)
already removes the p=2 local term. r/n/ncore.py::_pieces then loops over odd_primes_of(N)
(which INCLUDES 2) and subtracts the p=2 term a second time => D_N too small => E_N too large
=> T_N too large.  Fix: add the p=2 local term back once:
    term2(w) = log(2)^2 * 2^{-(1+w)} / (1 - 2^{-(1+w)}).
Equivalently LC.D_N_grid(w, N) (pass N) is correct; here we keep the cheap cached Dfull and add term2.
"""
import os, sys
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for _p in (ROOT, os.path.join(ROOT, "r", "n")):
    if _p not in sys.path: sys.path.insert(0, _p)
import numpy as np, math
import ncore as NC

_ORIG = NC._pieces


def term2(w):
    r = 2.0 ** (-(1.0 + w))
    return math.log(2.0) ** 2 * r / (1.0 - r)


def _pieces_fixed(w, N):
    D, PNv, Zv = _ORIG(w, N)
    if int(N) % 2 == 0:
        D = D + term2(np.asarray(w, dtype=np.complex128))
    return D, PNv, Zv


def patch(NCmod=None):
    (NCmod or NC)._pieces = _pieces_fixed
    return True


if __name__ == "__main__":
    import ll_core as LC
    w = np.array([0.24 + 0.3j, 0.25 + 1.1j, 0.3 - 0.7j, 0.12 + 2.0j])
    for N in (194, 262, 2986, 30030):
        D_orig, _, _ = _ORIG(w, N)
        D_fix, _, _ = _pieces_fixed(w, N)
        D_ref = LC.D_N_grid(w, N)
        print("N=%6d  max|orig-ref|=%.3e  max|fix-ref|=%.3e  max|term2|=%.3e"
              % (N, np.abs(D_orig - D_ref).max(), np.abs(D_fix - D_ref).max(), np.abs(term2(w)).max()))
    patch()
    print("PATCH CHECK OK; patched =", NC._pieces is _pieces_fixed)
