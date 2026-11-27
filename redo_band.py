
"""DECISIVE TEST: for band-limited h (psi supported in |tau|<=Xi), compare
   (1) <P>_true  = (2/phi) sum_chi | int_Gamma g_chi(s) conj(h(s))/(1+s) |ds| |^2   [true L'/L]
   (2) <P>_model = same but with the Dirichlet series for g_chi
   (3) <D>       = sum_{(n,N)=1} Lambda^2(n)/n |H(n)|^2,  H(n)=int_Gamma n^{-s}conj(h)/(1+s)|ds|
If (1)=(2) => my theorem stands (route-b wrong). If (1) != (2) => route-b is right."""
import numpy as np, math, json, sys
import ll_core as L

N, p = 194, 97
alpha, beta = 0.06, 0.125
T, dt = 40.0, 0.02

def psi_bump(tau, Xi):
    out = np.zeros_like(tau); m = np.abs(tau) < Xi
    out[m] = np.exp(-1.0/(1.0-(tau[m]/Xi)**2)); return out

def build_h(Xi, ts):
    tau = np.linspace(-Xi, Xi, 2001)
    ps = psi_bump(tau, Xi); wq = np.full(len(tau), tau[1]-tau[0]); wq[0]*=.5; wq[-1]*=.5
    hs = np.zeros((2, len(ts)), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        amps = ps*wq*np.exp(sig*tau)          # psi(tau) e^{sigma tau}
        hs[i] = (np.exp(1j*np.outer(ts, tau)) @ amps)/math.sqrt(2*math.pi)
    return hs

def run(Xi):
    ts = np.arange(-T, T+dt/2, dt); nt = len(ts)
    hs = build_h(Xi, ts)                       # (2, nt)
    # H(n)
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
    # model P
    CHI, js = L.char_table(p)
    chip = CHI[:, (nsk % p)-1]
    A = -(((lamk/np.sqrt(nsk))*H) @ chip.T)      # (nchi,)
    Pm = float(2.0/(p-1)*np.sum(np.abs(A)**2))
    # true P
    Atrue = np.zeros(len(js), dtype=complex)
    for i, sig in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+sig+1j*ts)
        for kk, t in enumerate(ts):
            s = sig + 1j*t
            g = L.g_chi(s, p, CHI)
            Atrue += g*fac[kk]
        Atrue *= dt
    Pt = float(2.0/(p-1)*np.sum(np.abs(Atrue)**2))
    return dict(Xi=Xi, P_true=Pt, P_model=Pm, D=Dv,
                ratio_true_model=(Pt/Pm if Pm>0 else None), ratio_true_D=(Pt/Dv if Dv>0 else None))

if __name__ == "__main__":
    out=[]
    for Xi in [1.0, 2.0, 3.0, 4.0, 5.0]:
        r = run(Xi); out.append(r)
        print(f"Xi={Xi:4.1f} e^Xi={math.exp(Xi):7.2f}  <P>true={r['P_true']:11.6f}  <P>model={r['P_model']:11.6f}  <D>={r['D']:11.6f}  true/model={r['ratio_true_model']:.4f}", flush=True)
    json.dump(out, open("redo_band.json","w"), indent=1)
