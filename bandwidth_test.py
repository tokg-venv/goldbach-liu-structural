
"""Test: for a band-limited boundary function h (Fourier support |xi| <= 1/w), is
   <P h,h> = <D h,h> (exactly)?  If yes, then <T h,h> = -<K h,h> and the
   'large quadratic form' can only come from h with bandwidth reaching log(N/2)."""
import numpy as np, math
import ll_core as L

N = 194; p = 97; alpha = 0.06; beta = 0.125
PR = L.primes_upto(N)                     # need n up to N for Lambda
Lam = np.zeros(N+1)
for q in PR:
    pk = q; lq = math.log(q)
    while pk <= N:
        Lam[pk] = lq; pk *= q
nmax = N
ns = np.arange(2, nmax+1)
lam_n = Lam[2:nmax+1]
keep = (lam_n > 0) & (np.gcd(ns, N) == 1)
ns = ns[keep]; lam_n = lam_n[keep]

def Hvals(w, t0=0.0, nt=40001, T=60.0):
    """H(n) = sum_sigma int n^{-(sigma+it)} conj(h)/(1+sigma+it) dt, h(t)=exp(-((t-t0)/w)^2)."""
    ts = np.linspace(-T, T, nt); dt = ts[1]-ts[0]
    h = np.exp(-((ts-t0)/w)**2)
    out = np.zeros(len(ns), dtype=complex)
    for sig in (alpha, beta):
        fac = h/(1+sig+1j*ts)
        for i, n in enumerate(ns):
            out[i] += n**(-sig)*np.trapezoid(fac*np.exp(-1j*ts*math.log(n)), ts)
    return out

def PH(w, t0=0.0):
    H = Hvals(w, t0)
    CHI, js = L.char_table(p)
    chi_n = CHI[:, (ns % p)-1]
    # A_chi = -sum_n lam_n chi(n) n^{-1/2} H(n)  -> build explicitly
    A = -((lam_n/np.sqrt(ns))*H)[None, :] @ chi_n.T
    return float(2.0/(p-1)*np.sum(np.abs(A)**2))

def DH(w, t0=0.0):
    H = Hvals(w, t0)
    return float(np.sum(lam_n**2/ns*np.abs(H)**2))

for w in [0.5, 1.0, 2.0, 4.0, 8.0]:
    Pv = PH(w); Dv = DH(w)
    print(f"w={w:4.1f}  <P>={Pv:12.6f}  <D>={Dv:12.6f}  <P>-<D>={Pv-Dv:12.6f}  ratio P/D={Pv/Dv if Dv>0 else float('nan'):.4f}", flush=True)
