
import sys, os, time, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import numpy as np
import ncore as NC
import ll_core as LC
import mpmath as mp
mp.mp.dps = 25

w = np.array([0.25 + 1j*(k*0.1) for k in range(-10, 11)] + [0.25+1j*(k*0.1) for k in range(-10,11)])
t0=time.time()
sv = 1*(1+w); out = np.array([LC._Psi_mp(mp.mpc(zz)) for zz in sv])
t1=time.time(); print("m=1 mpmath (%d evals): %.2fs" % (len(w), t1-t0))
t0=time.time()
for m in range(2, 25):
    c = LC.C_COEFF[m-1]
    if c==0: continue
    LC._Psi_series(m*(1+w))
t1=time.time(); print("m=2..24 series: %.2fs" % (t1-t0))

from scipy.special import zeta as scz
try:
    v = scz(1.25+2j, 1.0); print("scipy zeta complex ->", v, type(v))
except Exception as e:
    print("scipy zeta complex FAILED:", repr(e))

_B = LC._B
_BC = [float(_B[2*k])/math.factorial(2*k) for k in range(1,21)]
def zeta_derivs(u, Nn=64, K=20):
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    n = np.arange(Nn, dtype=float)
    base = 1.0 + n
    lb = np.log(base)
    E = np.exp(-u[:,None]*lb[None,:])
    S0 = E.sum(axis=1); S1 = -(E*lb[None,:]).sum(axis=1); S2 = (E*lb[None,:]**2).sum(axis=1)
    w_ = float(Nn) + 1.0; lw = math.log(w_)
    W = np.exp(-u*lw)
    um1 = u - 1.0
    T0 = w_/um1*W
    dT0 = -T0*lw - T0/um1
    d2T0 = W*(w_*lw**2/um1 + 2*w_*lw/um1**2 + 2*w_/um1**3)
    T1 = 0.5*W; dT1 = -0.5*lw*W; d2T1 = 0.5*lw**2*W
    Z = S0 + T0 + T1; Z1 = S1 + dT0 + dT1; Z2 = S2 + d2T0 + d2T1
    P = np.empty((len(u), K), np.complex128); Sd = np.empty((len(u), K), np.complex128)
    Sdd = np.empty((len(u), K), np.complex128)
    P[:,0] = u; Sd[:,0] = 1.0/u; Sdd[:,0] = -1.0/u**2
    for k in range(2, K+1):
        P[:,k-1] = P[:,k-2]*(u + (2*k-3))*(u + (2*k-2))
        Sd[:,k-1] = Sd[:,k-2] + 1.0/(u+(2*k-3)) + 1.0/(u+(2*k-2))
        Sdd[:,k-1] = Sdd[:,k-2] - 1.0/(u+(2*k-3))**2 - 1.0/(u+(2*k-2))**2
    for k in range(1, K+1):
        m2 = 2*k-1
        Q = _BC[k-1]*P[:,k-1]*np.exp(-(u+m2)*lw)
        a = Sd[:,k-1]-lw; b = Sdd[:,k-1]
        Z += Q; Z1 += Q*a; Z2 += Q*(a*a + b)
    return Z, Z1, Z2

us = [1.25+2j, 1.25+0.3j, 2.5+8j, 1.25+20j, 3.0+40j, 6.0+100j, 12.0+240j, 24.0+480j, 1.1+0.5j]
for u in us:
    Z,Z1,Z2 = zeta_derivs(np.array([u]))
    z  = mp.zeta(mp.mpc(u)); z1 = mp.zeta(mp.mpc(u), derivative=1); z2 = mp.zeta(mp.mpc(u), derivative=2)
    print("u=%9.3f%+9.3fi  |Z-z|=%.2e |Z1-z1|=%.2e |Z2-z2|=%.2e" % (u.real,u.imag, abs(Z[0]-complex(z)), abs(Z1[0]-complex(z1)), abs(Z2[0]-complex(z2))))
