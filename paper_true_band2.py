
"""FIXED: compute H(n) for ALL n (incl. even), so Ae_chi = log2 sum_k chi(2)^k 2^{-k/2} H(2^k)
   is nonzero.  Paper convention: A = A_prim(true contour) + Ae."""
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

def Hvec(ns, hs, ts):
    ln = np.log(ns.astype(float)); out = np.zeros(len(ns), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+sig+1j*ts)
        out += ns.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,ts))*fac[None,:], ts, axis=1)
    return out

def run(Xi):
    ts = np.arange(-T, T+dt/2, dt)
    hs = build_h(Xi, ts)
    nmax = 4000
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax: Lam[pk]=lq; pk*=q
    ns_all = np.arange(2, nmax+1); lam_all = Lam[2:nmax+1]
    nz = lam_all > 0
    nz_all, lam_nz = ns_all[nz], lam_all[nz]
    H_all = Hvec(nz_all, hs, ts)
    Hmap = dict(zip(nz_all.tolist(), H_all))
    Dv = float(np.sum(lam_nz[np.gcd(nz_all, N)==1]**2/nz_all[np.gcd(nz_all, N)==1]*
                      np.abs(H_all[np.gcd(nz_all, N)==1])**2))
    CHI,_ = L.char_table(p)
    c2 = CHI[:, 1]
    Ae = np.zeros(len(CHI), dtype=complex)
    for k in range(1, 12):
        n = 2**k
        if n in Hmap: Ae += c2**k*(2.0**(-k/2.0))*Hmap[n]
    Ae *= math.log(2.0)
    Atrue = np.zeros(len(CHI), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+sig+1j*ts)
        acc = np.zeros(len(CHI), dtype=complex)
        for kk, t in enumerate(ts):
            acc += L.g_chi(sig+1j*t, p, CHI)*fac[kk]
        Atrue += acc*dt
    f = 2.0/(p-1)
    return dict(Xi=Xi, D=Dv, Ae_norm=float(np.sum(np.abs(Ae)**2)),
                P_prim=float(f*np.sum(np.abs(Atrue)**2)),
                P_paper=float(f*np.sum(np.abs(Atrue+Ae)**2)),
                P_model_oddn=float(f*np.sum(np.abs(((lam_nz*np.gcd(nz_all,N)==1)/np.sqrt(nz_all)*(np.gcd(nz_all,N)==1)*H_all) @ CHI[:, (nz_all%p)-1].T)**2)) if False else None)

if __name__ == "__main__":
    out=[]
    for Xi in [2.0, 3.0]:
        r = run(Xi); out.append(r)
        print(f"Xi={Xi:4.1f} D={r['D']:10.6f}  P_prim={r['P_prim']:10.6f} (r={r['P_prim']/r['D']:.4f})  "
              f"P_paper={r['P_paper']:10.6f} (r={r['P_paper']/r['D']:.4f})  |Ae|^2={r['Ae_norm']:.3e}", flush=True)
    json.dump(out, open("paper_true_band2.json","w"), indent=1)
