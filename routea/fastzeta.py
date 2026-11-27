"""routea/fastzeta.py -- vectorised zeta / (log zeta)'' / D_N, any-shape arrays, ~1e-11 accuracy.
Euler-Maclaurin in s with analytic s-derivatives (digamma via scipy, trigamma via recurrence+asymptotic).
"""
import numpy as np, math, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ll_core as L
from scipy.special import psi as _digamma

_B = L._B
Nsum = 64; Kbern = 20

def digamma_arr(z):
    return _digamma(z)

def trigamma_arr(z, Nsh=24, K=14):
    z = np.asarray(z, dtype=np.complex128)
    tail = np.zeros_like(z)
    for j in range(Nsh):
        tail += 1.0/(z+j)**2
    inv = 1.0/(z+Nsh)
    ser = inv + 0.5*inv**2
    p = inv*inv
    for k in range(1, K+1):
        ser = ser + float(_B[2*k])*p*inv
        p = p*inv*inv
    return tail + ser

def zeta_derivs(w):
    """zeta(w), zeta'(w), zeta''(w) for an array w of any shape."""
    w = np.asarray(w, dtype=np.complex128)
    z = np.zeros_like(w); d1 = np.zeros_like(w); d2 = np.zeros_like(w)
    for n in range(1, Nsum+1):
        ln = math.log(n); e = n**(-w)
        z += e; d1 -= ln*e; d2 += ln*ln*e
    q = float(Nsum+1); lq = math.log(q); qm = q**(-w)
    a = w-1.0
    z = z + q*qm/a
    d1 = d1 + q*qm*(-lq/a - 1/a**2)
    d2 = d2 + q*qm*(lq*lq/a + 2*lq/a**2 + 2/a**3)
    z = z + 0.5*qm; d1 = d1 - 0.5*lq*qm; d2 = d2 + 0.5*lq*lq*qm
    psi_w = _digamma(w); tri_w = trigamma_arr(w)
    A = w.copy()
    for k in range(1, Kbern+1):
        m = 2*k-1
        if k > 1: A = A*(w+(m-2))*(w+(m-1))
        C = float(_B[2*k])/math.factorial(2*k)
        h = q**(-w-2*k+1)
        dW = _digamma(w+m)-psi_w
        d2W = trigamma_arr(w+m)-tri_w
        Ap = A*dW; App = A*(dW*dW+d2W)
        hp = -lq*h; hpp = lq*lq*h
        z += C*A*h; d1 += C*(Ap*h+A*hp); d2 += C*(App*h+2*Ap*hp+A*hpp)
    return z, d1, d2

def zeta_arr(w):
    return zeta_derivs(w)[0]

def Psi_arr(w):
    z, d1, d2 = zeta_derivs(w)
    return d2/z - (d1/z)**2

def _rm_small_primes(w_arr, N):
    w_arr = np.asarray(w_arr, dtype=np.complex128)
    out = np.zeros_like(w_arr)
    ps = [2]
    if N:
        n = int(N)
        for q in L.primes_upto(int(math.isqrt(n))+1):
            if n % q == 0:
                while n % q == 0: n //= q
                if q not in ps: ps.append(int(q))
        if n > 1 and n not in ps: ps.append(int(n))
    for q in ps:
        r = q**(-(1+w_arr)); out += math.log(q)**2*r/(1-r)
    return out

def D_arr(w, N=None, M=None):
    """D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w} (analytic continuation), vectorised in w."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    if M is None: M = len(L.C_COEFF)
    cs = np.array(L.C_COEFF[:M], dtype=float)[:, None]
    keep = cs[:, 0] != 0
    cs = cs[keep]; ms = (np.arange(1, M+1)[keep])[:, None]
    W2 = ms*(1.0+w)[None, :]
    P2 = Psi_arr(W2)
    return (cs*P2).sum(axis=0) - _rm_small_primes(w, N)
