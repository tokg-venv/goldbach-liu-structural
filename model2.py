
"""Accurate evaluation of the Li-Liu model terms for small w, via analytic continuation.

  D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w}
         = sum_{j>=1} Q(j(1+w)) - (primes p|N contributions)
  with Q(s) = sum_p log^2(p) p^{-s} = sum_{l>=1} mu(l) l (log zeta)''(l s).

  log P_N(w) = sum_{p>2} [ log(1+p^{-w}/(p-2)) - p^{-w}/(p-2) ]
             + sum_{r>=0} 2^r P(1+w+r)
             - sum_{p|N,p>2} log(1+p^{-w}/(p-2)),
  with P(s) = sum_p p^{-s} = sum_{k>=1} mu(k) log zeta(k s)/k.
"""
import numpy as np, math
import mpmath as mp
mp.mp.dps = 30

def mu(n):
    k=n; cnt=0; d=2
    while d*d<=k:
        if k%d==0:
            k//=d; cnt+=1
            if k%d==0: return 0
        d+=1
    if k>1: cnt+=1
    return -1 if cnt%2 else 1

MUS = {n: mu(n) for n in range(1, 60)}

def logzeta(s):
    return mp.log(mp.zeta(s))

def logzeta_d2(s):
    z = mp.zeta(s); z1 = mp.zeta(s, derivative=1); z2 = mp.zeta(s, derivative=2)
    return z2/z - (z1/z)**2

def Pprime(s, kmax=60):
    """P(s)=sum_p p^{-s} = sum_k mu(k) log zeta(k s)/k."""
    tot = mp.mpf(0)
    for k in range(1, kmax+1):
        if MUS[k] == 0: continue
        ks = k*s
        if mp.re(ks) <= 1: 
            kmax_eff = k; break
        tot += MUS[k]*logzeta(ks)/k
    return tot

def Q(s, lmax=30):
    """Q(s)=sum_p log^2 p p^{-s} = sum_l mu(l) l (log zeta)''(l s)."""
    tot = mp.mpc(0)
    for l in range(1, lmax+1):
        if MUS[l] == 0: continue
        ls = l*s
        if mp.re(ls) <= 1: continue
        tot += MUS[l]*l*logzeta_d2(ls)
    return tot

def D_full(w, jmax=40, lmax=30):
    """sum_n Lambda^2(n) n^{-1-w} for Re w>0, via D = sum_j Q(j(1+w))."""
    s1 = 1+w
    tot = mp.mpc(0)
    for j in range(1, jmax+1):
        tot += Q(j*s1, lmax)
    return tot

if __name__ == "__main__":
    import numpy as np
    # validation: direct summation at w where it converges
    def primes_upto(n):
        s=np.ones(n+1,bool); s[:2]=False
        for i in range(2,int(n**0.5)+1):
            if s[i]: s[i*i::i]=False
        return np.nonzero(s)[0]
    PR = primes_upto(2_000_000); PRo=PR[PR>2]; LP2=np.log(PRo.astype(float))**2
    def D_direct(w, X=2_000_000.0):
        w=complex(w); tot=0.0
        for p,lp2 in zip(PRo, LP2):
            r=p**(-(1+w)); tot+=lp2*r/(1-r)
        return tot
    print("validation of D via Mobius/derivative formula:")
    for w in [2.0, 1.0, 0.5, 0.3]:
        a = complex(D_full(mp.mpc(w)))
        b = D_direct(w)
        print(f"  w={w}: formula={a:.10f}  direct={b:.10f}  diff={abs(a-b):.2e}")
