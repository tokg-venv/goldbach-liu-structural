
"""DECISIVE: paper convention = g_194 = g_prim + e_chi.  Compute the TRUE contour integral
   A_chi = int_Gamma g_194(s) conj(h(s))/(1+s) |ds|  and compare <P> with <D>.
   A_chi = A_prim(true contour) + Ae_chi,  Ae_chi = log2 * sum_k chi(2)^k 2^{-k/2} H(2^k)."""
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
    Hs = dict(zip(nsk.tolist(), H))
    Dv = float(np.sum(lamk**2/nsk*np.abs(H)**2))
    CHI,_ = L.char_table(p)
    c2 = CHI[:, 1]
    # Ae_chi = log2 * sum_k chi(2)^k 2^{-k/2} H(2^k)
    Ae = np.zeros(len(CHI), dtype=complex)
    for k in range(1, 12):
        n = 2**k
        if n in Hs:
            Ae += c2**k * (2.0**(-k/2.0)) * Hs[n]
    Ae *= math.log(2.0)
    # true primitive contour integral
    Atrue = np.zeros(len(CHI), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+sig+1j*ts)
        acc = np.zeros(len(CHI), dtype=complex)
        for kk, t in enumerate(ts):
            acc += L.g_chi(sig+1j*t, p, CHI)*fac[kk]
        Atrue += acc*dt
    P_prim_true = float(2.0/(p-1)*np.sum(np.abs(Atrue)**2))
    P_paper_true = float(2.0/(p-1)*np.sum(np.abs(Atrue + Ae)**2))
    return dict(Xi=Xi, D=Dv, P_prim_true=P_prim_true, P_paper_true=P_paper_true,
                ratio_prim=P_prim_true/Dv, ratio_paper=P_paper_true/Dv)

if __name__ == "__main__":
    out=[]
    for Xi in [2.0, 3.0]:
        r = run(Xi); out.append(r)
        print(f"Xi={Xi:4.1f}  D={r['D']:10.6f}  P_prim_true={r['P_prim_true']:10.6f} (r={r['ratio_prim']:.4f})  "
              f"P_paper_true={r['P_paper_true']:10.6f} (r={r['ratio_paper']:.4f})", flush=True)
    json.dump(out, open("paper_true_band.json","w"), indent=1)
