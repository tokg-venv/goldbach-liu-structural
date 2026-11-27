"""r/n/verify.py -- validation of the general-N g_chi (paper convention) used in task-32.

(1) hurwitz_z_zd vs mpmath zeta and mpmath derivative.
(2) g_paper_grid(194) [direct mod-194 Hurwitz] == g_euler_2p(97) [g_prim + e_chi(2)]
    == audit/a g_imprim_grid (the previously audited implementation).
(3) THE KEY DERIVATION CHECK, at a MULTI-PRIME modulus N=210=2*3*5*7, at u=2.5 where the
    Euler product converges absolutely: for every odd chi mod 210 verify
        (L'/L)(u, chi mod N) = (L'/L)(u, chi*) + sum_{p|N, p nmid d} chi*(p) log p/(p^u - chi*(p))
    i.e. paper (3.7)/(3.8).  LHS from direct mod-N Hurwitz; RHS from the absolutely
    convergent Dirichlet/Euler series for the primitive chi*.
"""
import numpy as np, math, sys, os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n")); sys.path.insert(0, os.path.join(ROOT, "audit", "a"))
import mpmath as mp
mp.mp.dps = 25
import ll_core as LC
import ncore as NC
import g_imprim as GI

print("== (1) Hurwitz zeta + d/du zeta vs mpmath ==")
us = np.array([0.6+3.1j, 1.1+0j, 2.5+0.7j, 0.55-12j])
av = np.array([1/97, 5/97, 0.7, 0.125])
Z, Zd = NC.hurwitz_z_zd(us, av)
e1 = e2 = 0.0
for i, uu in enumerate(us):
    for j, aa in enumerate(av):
        z = complex(mp.zeta(mp.mpc(uu), mp.mpf(aa)))
        zd = complex(mp.diff(lambda t: mp.zeta(t, mp.mpf(aa)), mp.mpc(uu)))
        e1 = max(e1, abs(Z[j, i] - z)); e2 = max(e2, abs(Zd[j, i] - zd))
print(f"  max|Z-mpmath| = {e1:.2e}   max|Zd-mpmath| = {e2:.2e}")

print("== (2) three routes for the paper g_chi at N=194 (p=97) ==")
ss = np.array([0.10+0.3j, 0.10+7.7j, 0.125-2.1j, 0.06+0j])
gdir = NC.g_paper_grid(194, ss)
geul = NC.g_euler_2p(97, ss)
gaud = GI.g_imprim_grid(ss, p=97)                    # (nch, ns) audit/a ordering
print("  gdir shape", gdir.shape, "geul", geul.shape, "gaud", gaud.shape)
d1 = np.abs(gdir - geul).max() / np.abs(gdir).max()
d2 = np.abs(gdir - gaud.T).max() / np.abs(gdir).max()
print(f"  max rel diff direct-vs-euler = {d1:.2e};  direct-vs-audit/a = {d2:.2e}")
print("  sample |g| =", np.round(np.abs(gdir[0, :4]), 5))

print("== (3) Euler-factor identity (3.7)/(3.8) at N=210=2*3*5*7, u=2.5+0.7i ==")
N = 210
primes = NC.odd_primes_of(N // 2)          # [3,5,7]
tabs = [NC.full_char_table(p) for p in primes]
print("  primes:", primes, "local table sizes:", [t.shape for t in tabs])
import itertools
tuples = list(itertools.product(*[range(p - 1) for p in primes]))
signs = [np.array([tabs[i][j, p - 2].real for j in range(p - 1)]) for i, p in enumerate(primes)]
keep = [t for t in tuples if np.prod([signs[i][t[i]] for i in range(len(t))]) < 0]
print(f"  #odd characters mod {N} = {len(keep)}  (expect phi/2 = {NC.totient(N)//2})")
u = mp.mpc("2.5", "0.7"); uu = complex(u)
# LHS: direct mod-N Hurwitz
a, CHI = NC.get_table(N)
Zc, Zdc = NC.hurwitz_z_zd(np.array([uu]), a / float(N))
print("  table check:", a.shape, CHI.shape)
S = CHI @ Zc[:, 0]; Sd = CHI @ Zdc[:, 0]
L = (N ** (-np.array([uu])))[0] * S
Lp = (N ** (-np.array([uu])))[0] * (Sd - math.log(N) * S)
gdir210 = Lp / L
# RHS
PR = LC.primes_upto(300000).astype(float)        # for absolutely conv. series at Re u=2.5
LP2 = np.log(PR)
Lam = np.zeros(int(PR[-1]) + 1)
for q in LC.primes_upto(int(PR[-1])):
    pk, lq = int(q), math.log(int(q))
    while pk <= PR[-1]:
        Lam[pk] = lq; pk *= q
worst = 0.0; worst_e = 0.0
# a-ordering of CHI rows corresponds to keep-ordering; use a to build chi*(n) per character
for r, t in enumerate(keep):
    d = 1
    for i, p in enumerate(primes):
        if t[i] != 0: d *= p
    # chi* values on n coprime to d
    def chip(n):
        v = 1.0 + 0j
        for i, p in enumerate(primes):
            if t[i] != 0:
                if n % p == 0: return 0j
                v *= tabs[i][t[i], (n % p) - 1]
        return v
    # primitive L'/L at u by absolutely convergent Dirichlet series  -sum Lambda(n) chi*(n) n^{-u}
    n = np.arange(1, len(Lam)); lam = Lam[1:]
    msk = lam > 0
    ns = n[msk]
    vals = np.array([chip(int(nn)) for nn in ns])
    gprim = -np.sum(lam[msk] * vals * ns.astype(float) ** (-uu))
    # Euler factors for p|N, p nmid d  (MUST include p=2: d is odd so 2 always qualifies)
    etot = 0j
    for p in [2] + primes:
        if d % p == 0: continue
        c = chip(p)
        etot += c * math.log(p) / (p ** uu - c)
    rhs = gprim + etot
    lhs = gdir210[r]
    e = abs(lhs - rhs) / max(1.0, abs(rhs))
    if e > worst: worst = e; worst_e = (r, t, d, lhs, rhs)
print(f"  max relative error over {len(keep)} chars: {worst:.2e}")
print("  worst:", worst_e[:3], " lhs=", np.round(worst_e[3], 8), " rhs=", np.round(worst_e[4], 8))
print("== DONE ==")
