
"""Accurate P_N(w) with a robust analytic tail; check the A.4 constant."""
import numpy as np, math
from model import PR, S_ser, zeta
from scipy.special import gamma as Gamma

PRo = PR[PR>2]; LPR = np.log(PRo.astype(float))

def tail_int(X, w, npts=4000, V=None):
    """int_X^inf u^{-1-w}/log u du  via u = X e^v."""
    c, t = w.real, w.imag
    if V is None: V = 60.0/max(c, 1e-8)
    v = np.linspace(0, V, npts)
    wc = complex(c, t)
    f = np.exp(-wc*v)/(math.log(X)+v)
    res = np.trapezoid(f, v)
    return X**(-wc)*res

def logPN(w, N, X=3_000_000.0):
    wc = complex(w)
    tot = 0.0
    for p, lp in zip(PRo, LPR):
        if N % p:
            tot += np.log1p(p**(-wc)/(p-2))
    tot += tail_int(X, wc) - 0.5*tail_int(X, 2*wc.real, 1) # crude 2nd-order
    return tot

def PN(w, N):
    return math.exp(logPN(w, N).real) * np.exp(1j*logPN(w, N).imag)

def K_N_beta(s, z, SN, N, w):
    Km = (Gamma(0.5-s)*Gamma(w)/Gamma(0.5+z)
          + Gamma(0.5-z)*Gamma(w)/Gamma(0.5+s)
          - Gamma(0.5-s)*Gamma(0.5-z)/Gamma(1-s-z))
    return N**(-w)*SN*zeta(w)*PN(w, N)*Km

if __name__=="__main__":
    N=194; SN=S_ser(N)
    print("P_N(w):")
    for w in [0.02,0.04,0.08,0.16,0.5]:
        p = PN(w,N).real
        print(f"  w={w}: P_N={p:8.3f}   w*P_N={w*p:6.3f}")
    print("\nD_N(2s) vs 1/(4s^2) and K_N(s,conj s) :")
    from model2 import D_full
    import mpmath as mp
    mp.mp.dps=25
    for a in [0.10,0.06,0.04]:
        dn = float(mp.re(D_full(mp.mpc(2*a))))
        kn = K_N_beta(a, a, SN, N, 2*a).real
        print(f"  a={a:<5} D={dn:10.3f} 1/(4a^2)={1/(4*a*a):10.3f} | K={kn:10.3f} K+1/(4a^2)={kn+1/(4*a*a):8.3f}")
