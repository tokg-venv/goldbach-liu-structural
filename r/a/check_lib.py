"""Validation of r/a/lib_k.py: P_N Euler product, zeta, K_N normalisation."""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
sys.path.insert(0, K.ROOT)
import ll_core as LC
import mpmath as mp
mp.mp.dps = 30

N = 194
print("=== zeta accuracy (hurwitz vs mpmath) ===")
for w in [0.88 + 0j, 0.88 + 4.1j, 0.88 - 12j, 0.88 + 24.0j, 0.76 + 1.3j]:
    a = complex(K.zeta_c(np.array([w]))[0]); b = complex(mp.zeta(mp.mpc(w)))
    print(f"  w={w!s:>20s}  num={a:.12f}  mp={b:.12f}  |diff|={abs(a-b):.2e}")

print("=== P_N: Euler product vs ll_core.P_N, and X-stability ===")
for w in [0.12 + 0j, 0.12 + 0.5j, 0.12 + 2.0j, 0.24 + 0j, 0.25 + 3.0j, 0.4 + 0.3j]:
    p1 = complex(K.P_N(np.array([w]), N, X=20000)[0])
    p2 = complex(K.P_N(np.array([w]), N, X=200000)[0])
    p3 = complex(LC.P_N(w, N))
    print(f"  w={w!s:>16s}  X=2e4:{p1:.10f}  X=2e5:{p2:.10f}  ll_core:{p3:.10f}  rel12={abs(p1-p2)/abs(p1):.1e} rel13={abs(p1-p3)/abs(p1):.1e}")

print("=== K_N_fact vs K_N_beta at (s,z)=(1+0.3j, 1-0.15j) and (0.06+1j,0.06-0.5j) ===")
SN = K.S_ser(N)
for s, z in [(1.0 + 0.3j, 1.0 - 0.15j), (0.06 + 1.0j, 0.06 - 0.5j), (0.1 + 0.2j, 0.125 + 0.1j)]:
    f = complex(LC.K_N_fact(s, z, SN, N)); b = complex(LC.K_N_beta(s, z, SN, N))
    print(f"  s={s!s:>16s} z={z!s:>16s}  fact={f:.10e}  beta={b:.10e}  rel={abs(f-b)/abs(f):.2e}")

print("=== kernel diagonal check: K_N(sigma,sigma) vs -1/(4sigma^2)+c/sigma ===")
for sig in [0.04, 0.06, 0.10]:
    k = complex(LC.K_N_fact(sig + 0j, sig + 0j, SN, N))
    print(f"  sigma={sig}: K_N(sig,sig)={k.real:.6f}  -1/(4s^2)={-1/(4*sig**2):.4f}  K+1/(4s^2)={k.real+1/(4*sig**2):.4f}")

print("=== packed symbol ksymbol(rho, 0) sanity ===")
for Nn in (194, 262, 382):
    for rho in (0.12, 0.125+0.06, 0.25):
        v = K.ksymbol(rho, np.array([0.0]), Nn)[0]
        print(f"  N={Nn} rho={rho:.3f}: {v:.6f}")
