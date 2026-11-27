
"""Rigorous check of the structural identity, with the n-sum extended well beyond N.

For h a boundary function with t-Fourier support |xi| <= Xi and e^Xi < N/2:
    <P_N h,h> = <D_N h,h> = sum_{(n,N)=1} Lambda^2(n)/n |H(n)|^2 ,   H(n)=int_Gamma n^{-s} conj(h)/(1+s)|ds|.
"""
import numpy as np, math, json
import ll_core as L

def build(N, nmax):
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam

def Hvals(ns, w, alpha, beta, t0=0.0, nt=60001, T=120.0):
    ts = np.linspace(-T, T, nt)
    h = np.exp(-((ts-t0)/w)**2)
    out = np.zeros(len(ns), dtype=complex)
    ln = np.log(ns.astype(float))
    for sig in (alpha, beta):
        fac = h/(1+sig+1j*ts)
        F = np.exp(-1j*np.outer(ln, ts))          # (n, t)
        out += ns.astype(float)**(-sig)*np.trapezoid(F*fac[None, :], ts, axis=1)
    return out

def forms(N, p, alpha, beta, w, nmax=4000):
    CHI, js = L.char_table(p)
    Lam = build(N, nmax)
    ns = np.arange(2, nmax+1)
    lam = Lam[2:nmax+1]
    keep = (lam > 0) & (np.gcd(ns, N) == 1)
    nsk, lamk = ns[keep], lam[keep]
    H = Hvals(nsk, w, alpha, beta)
    Dv = float(np.sum(lamk**2/nsk*np.abs(H)**2))
    chip = CHI[:, (nsk % p)-1]
    A = -(((lamk/np.sqrt(nsk))*H) @ chip.T)
    Pv = float(2.0/(p-1)*np.sum(np.abs(A)**2))
    return Pv, Dv

if __name__ == "__main__":
    out = []
    for N, p in [(194, 97), (398, 199)]:
        print(f"--- N={N} (N/2={N/2}) ---", flush=True)
        for w in [4.0, 2.0, 1.5, 1.0, 0.7, 0.5, 0.35, 0.25]:
            Pv, Dv = forms(N, p, 0.06, 0.125, w)
            print(f"  w={w:4.2f} (xi~{1/w:.2f}, e^xi={math.exp(1/w):7.2f})  <P>={Pv:12.6f}  <D>={Dv:12.6f}  P/D={Pv/Dv if Dv>0 else float('nan'):.6f}", flush=True)
            out.append(dict(N=N, w=w, xi=1/w, P=Pv, D=Dv, ratio=Pv/Dv if Dv>0 else None))
    json.dump(out, open("band_identity.json","w"), indent=1)
