
"""Diagonal analysis of the Li-Liu residual kernel E_N(s,sbar)."""
import numpy as np, math
from hurwitz import hurwitz, hurwitz_d
from gram_probe import char_matrix
from scipy.special import gamma as Gamma

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423

def primes_upto(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]

def sing_series(N):
    n=N; out=1.0
    for p in primes_upto(int(math.isqrt(N))+1):
        if n%p==0:
            while n%p==0: n//=p
            if p>2: out*=(p-1)/(p-2)
    if n>2: out*=(n-1)/(n-2)
    return 2*C2*out

PR = primes_upto(1_000_000)
LOGP2 = np.log(PR.astype(float))**2
PRo = PR[PR>2]

def PN_w(w):
    w = np.atleast_1d(np.asarray(w, dtype=complex))
    out = np.ones_like(w)
    for p in PRo[:3000]:
        out *= (1 + p**(-w)/(p-2))
    return out

def _zeta_scalar(w):
    return complex(hurwitz(w, np.array([1.0]))[0])

def _B(a,b):
    return Gamma(a)*Gamma(b)/Gamma(a+b)

def K_N(s, zb, SN, N):
    w = s+zb
    SNw = SN*_zeta_scalar(w)*PN_w(w)[0]
    Km = (_B(0.5-s, w) + _B(0.5-zb, w) - _B(0.5-s, 0.5-zb))
    return N**(-w)*SNw*Km

def _dN_scalar(w, X=1_000_000.0):
    tot = 0.0
    for p, lp2 in zip(PRo, LOGP2[PR>2]):
        if p > X: break
        r = p**(-(1+w))
        tot += lp2*r/(1-r)
    tot += X**(-w)*(math.log(X)/w + 1/w**2)
    return tot

if __name__ == "__main__":
    p = 97; N = 2*p; SN = sing_series(N)
    CHI, js = char_matrix(p); av=np.arange(1,p)/p
    print(f"N={N} S(N)={SN:.4f} chars={len(js)}")
    print("--- paper A.4 cancellation: D_N(2s) ~ 1/(4s^2), K_N(s,sbar) ~ -1/(4s^2)")
    for alpha in [0.10,0.06,0.04,0.02,0.01]:
        dn=_dN_scalar(2*alpha); kn=K_N(alpha,alpha,SN,N)
        print(f"  a={alpha:<5} D_N(2a)={dn:11.4f} 1/(4a^2)={1/(4*alpha**2):11.4f} resid={dn-1/(4*alpha**2):9.4f} | K_N={kn.real:11.4f} K_N+1/(4a^2)={kn.real+1/(4*alpha**2):9.4f}")
    print("--- diagonal of E_N at various heights (alpha=0.04)")
    alpha=0.04
    for t in [0.0, 2.0, 5.0, 14.1, 21.0]:
        si = alpha+1j*t
        L = (p**(-(0.5+si)))*(CHI@hurwitz(0.5+si, av))
        Lp= (p**(-(0.5+si)))*(CHI@hurwitz_d(0.5+si, av)) - math.log(p)*L
        g = Lp/L
        PNss = (2.0/(p-1))*np.sum(np.abs(g)**2)
        DN = _dN_scalar(2*alpha); KN = K_N(si, np.conj(si), SN, N)
        print(f"  t={t:5.1f}  P={PNss:10.3f}  D={DN:10.3f}  K={KN.real:10.3f}  E={PNss-DN-KN.real:10.3f}  |K|={abs(KN):10.3f}")
