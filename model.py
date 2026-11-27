
"""Accurate model quantities for the Li-Liu residual."""
import numpy as np, math
from scipy.special import gamma as Gamma
import scipy.integrate as si

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423

def primes_upto(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]

PR = primes_upto(3_000_000)
PRo = PR[PR>2]
LP2 = np.log(PRo.astype(float))**2

def S_ser(N):
    n=N; out=1.0
    for p in PR:
        if p*p>n: break
        if n%p==0:
            while n%p==0: n//=p
            if p>2: out*=(p-1)/(p-2)
    if n>2: out*=(n-1)/(n-2)
    return 2*C2*out

def _tail_int(X, ex):
    """real integral int_X^inf u^{-ex}/log u du  (ex real >1)"""
    def f(u): return u**(-ex)/math.log(u)
    return si.quad(f, X, np.inf, limit=400, epsabs=1e-13, epsrel=1e-11)[0]

def _tail_logP(w, X):
    """sum_{p>X} log(1+p^{-w}/(p-2)); PNT density, split real/imag."""
    c, t = w.real, w.imag
    def parts(ex):
        # int_X^inf u^{-ex} e^{-i t log u}/log u du  with ex real
        def fr(u): return u**(-ex)*math.cos(t*math.log(u))/math.log(u)
        def fi(u): return -u**(-ex)*math.sin(t*math.log(u))/math.log(u)
        return (si.quad(fr, X, np.inf, limit=400, epsabs=1e-13, epsrel=1e-11)[0]
                + 1j*si.quad(fi, X, np.inf, limit=400, epsabs=1e-13, epsrel=1e-11)[0])
    return parts(1+c) - 0.5*parts(2+2*c)

def logP_N(w, N, X=3_000_000.0):
    wc = complex(w)
    tot = 0.0
    for p in PRo:
        if N % p:
            tot += np.log1p(p**(-wc)/(p-2))
    return tot + _tail_logP(wc, X)

def P_N(w, N, X=3_000_000.0):
    return np.exp(logP_N(w, N, X))

def zeta(w):
    """Riemann zeta for Re w>0 via Euler-Maclaurin (vectorised scalar)."""
    import numpy as np
    w = complex(w); N=64; K=20
    tot = 0.0
    for n in range(1, N+1):
        tot += n**(-w)
    w2 = N+1.0
    tot += w2**(1-w)/(w-1) + 0.5*w2**(-w)
    # Bernoulli
    from fractions import Fraction
    B = [Fraction(0)]*65; B[0]=Fraction(1)
    for m in range(1,65):
        B[m] = -sum(Fraction(math.comb(m+1,k))*B[k] for k in range(m))/Fraction(m+1)
    rs = 1.0+0j
    for k in range(1, K+1):
        m = 2*k-1
        rs = w if k==1 else rs*(w+(m-2))*(w+(m-1))
        tot += float(B[2*k])/math.factorial(2*k)*rs*w2**(-w-2*k+1)
    return tot

def D_N(w, X=3_000_000.0):
    """sum_n Lambda^2(n) n^{-1-w} = sum_p log^2 p/(p^{1+w}-1) with analytic tail."""
    w = complex(w)
    tot = 0.0
    for p, lp2 in zip(PRo, LP2):
        r = p**(-(1+w))
        tot += lp2*r/(1-r)
    # tail: sum_{p>X} log^2 p p^{-1-w} ~ int_X^inf log u u^{-1-w} du
    tot += X**(-w)*(math.log(X)/w + 1/w**2)
    return tot

def X1(s):
    return Gamma((1.5-s)/2)/Gamma((1.5+s)/2)

def K_N_beta(s, z, SN, N, X=3_000_000.0):
    """(2.11): K_N = N^{-s-z} S_N(s+z) K_-(s,z), S_N(w)=S(N) zeta(w) P_N(w)."""
    w = s+z
    Km = (Gamma(0.5-s)*Gamma(w)/Gamma(0.5+z)
          + Gamma(0.5-z)*Gamma(w)/Gamma(0.5+s)
          - Gamma(0.5-s)*Gamma(0.5-z)/Gamma(1-s-z))
    return N**(-w)*SN*zeta(w)*P_N(w, N, X)*Km

def K_N_fact(s, z, SN, N, X=3_000_000.0):
    """(2.12): K_N = S(N)(pi/N)^{s+z} P_N(s+z) zeta(1-s-z) X1(s)X1(z)."""
    w = s+z
    return SN*(math.pi/N)**w*P_N(w, N, X)*zeta(1-w)*X1(s)*X1(z)

if __name__=="__main__":
    N=194; SN=S_ser(N)
    print("S(N)=",SN)
    print("P_N(w) for w =", [(w, round(float(np.real(P_N(w,N))),4)) for w in [0.02,0.08,0.16,0.5,1.0,2.0]])
    print("\n(2.11) vs (2.12) at w=2, s=1.0, z=1.0 :")
    s=1.0+0.3j; z=1.0-0.15j
    b=K_N_beta(s,z,SN,N); f=K_N_fact(s,z,SN,N)
    print("  beta-form =",b,"\n  fact-form =",f,"\n  ratio =",b/f)
    print("\n(2.11) vs (2.12) at small w: s=0.04+0j, z=0.04+0j")
    s=0.04+0j; z=0.04+0j
    b=K_N_beta(s,z,SN,N); f=K_N_fact(s,z,SN,N)
    print("  beta-form =",b,"\n  fact-form =",f,"\n  ratio =",b/f)
