
"""Vectorised Hurwitz zeta via Euler-Maclaurin (complex s, array of a)."""
import numpy as np, math
from fractions import Fraction

def _bernoulli(m):
    B = [Fraction(0)] * (m + 1); B[0] = Fraction(1)
    for n in range(1, m + 1):
        B[n] = -sum(Fraction(math.comb(n + 1, k)) * B[k] for k in range(n)) / Fraction(n + 1)
    return B
_B = _bernoulli(64)

def hurwitz(s, a, N=64, K=20):
    a = np.asarray(a, dtype=np.complex128)
    tot = np.zeros_like(a)
    for n in range(N):
        tot += (a + n) ** (-s)
    w = a + N
    tot += w ** (1 - s) / (s - 1)
    tot += 0.5 * w ** (-s)
    rs = np.ones_like(a)
    for k in range(1, K + 1):
        m = 2 * k - 1
        rs = np.full_like(a, s) if k == 1 else rs * (s + (m - 2)) * (s + (m - 1))
        c = float(_B[2 * k]) / math.factorial(2 * k)
        tot += c * rs * w ** (-s - 2 * k + 1)
    return tot

def hurwitz_d(s, a, h=1e-6, **kw):
    return (hurwitz(complex(s) + h, a, **kw) - hurwitz(complex(s) - h, a, **kw)) / (2 * h)

if __name__ == "__main__":
    import mpmath as mp
    mp.mp.dps = 30
    worst_z = worst_d = 0.0
    for s in [0.6+3.1j, 1.1+0j, 0.55-12.0j, 2.0+20.0j, 0.6+40.0j]:
        av = np.array([1/97, 5/97, 50/97, 0.7])
        z = hurwitz(complex(s), av); d = hurwitz_d(complex(s), av)
        for i, a in enumerate(av):
            mz = complex(mp.zeta(mp.mpc(s), mp.mpf(a)))
            md = complex(mp.zeta(mp.mpc(s), mp.mpf(a), 1))
            ez, ed = abs(z[i]-mz), abs(d[i]-md)
            worst_z = max(worst_z, ez); worst_d = max(worst_d, ed)
            print(f"s={s} a={a:.4f}  zerr={ez:.1e}  derr={ed:.1e}")
    print("worst:", worst_z, worst_d)
