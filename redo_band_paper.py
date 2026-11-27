
"""Re-do the band-limited test with the PAPER's character convention:
   g_paper(s) = g_prim(s) + e_chi(1/2+s),  e_chi(u) = chi(2) log2 / (2^u - chi(2)).
Question: is <P h,h> = <D h,h> for band-limited h (with the CORRECT convention)?"""
import numpy as np, math, json
import ll_core as L

N, p = 194, 97
alpha, beta = 0.06, 0.125
T, dt = 40.0, 0.02

def psi_bump(tau, Xi):
    o = np.zeros_like(tau); m = np.abs(tau) < Xi
    o[m] = np.exp(-1.0/(1.0-(tau[m]/Xi)**2)); return o

def build_h(Xi, ts):
    tau = np.linspace(-Xi, Xi, 2001)
    ps = psi_bump(tau, Xi); wq = np.full(len(tau), tau[1]-tau[0]); wq[0]*=.5; wq[-1]*=.5
    hs = np.zeros((2, len(ts)), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        hs[i] = (np.exp(1j*np.outer(ts, tau)) @ (ps*wq*np.exp(sig*tau)))/math.sqrt(2*math.pi)
    return hs

def e_chi_vec(s, CHI):
    c2 = CHI[:, 1]                      # chi(2)
    two_u = 2.0**s
    return c2*math.log(2.0)/(two_u - c2)

def run(Xi):
    ts = np.arange(-T, T+dt/2, dt)
    hs = build_h(Xi, ts)
    nmax = 4000
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax: Lam[pk]=lq; pk*=q
    ns = np.arange(2, nmax+1); lam = Lam[2:nmax+1]
    keep = (lam>0) & (np.gcd(ns, N)==1); nsk, lamk = ns[keep], lam[keep]
    ln = np.log(nsk.astype(float))
    H = np.zeros(len(nsk), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+sig+1j*ts)
        H += nsk.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,ts))*fac[None,:], ts, axis=1)
    Dv = float(np.sum(lamk**2/nsk*np.abs(H)**2))
    CHI,_ = L.char_table(p)
    chip = CHI[:, (nsk % p)-1]
    Ap = -(((lamk/np.sqrt(nsk))*H) @ chip.T)        # primitive convention
    # paper convention: add e_chi contour integral
    Ae = np.zeros(len(CHI), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+sig+1j*ts)
        for kk, t in enumerate(ts):
            Ae += e_chi_vec(sig+1j*t, CHI)*fac[kk]
        Ae *= dt
    Aprim = float(2.0/(p-1)*np.sum(np.abs(Ap)**2))
    Apaper = float(2.0/(p-1)*np.sum(np.abs(Ap+Ae)**2))
    return dict(Xi=Xi, P_prim=Aprim, P_paper=Apaper, D=Dv,
                ratio_prim=(Aprim/Dv if Dv>0 else None), ratio_paper=(Apaper/Dv if Dv>0 else None))

if __name__ == "__main__":
    out=[]
    for Xi in [1.0, 2.0, 3.0, 4.0, 5.0]:
        r = run(Xi); out.append(r)
        print(f"Xi={Xi:4.1f} e^Xi={math.exp(Xi):7.2f}  P_prim={r['P_prim']:11.6f}  P_paper={r['P_paper']:11.6f}  D={r['D']:11.6f}  "
              f"prim/D={r['ratio_prim']:.4f}  paper/D={r['ratio_paper']:.4f}", flush=True)
    json.dump(out, open("redo_band_paper.json","w"), indent=1)
