"""rig/s2/diag.py -- task-19 diagnostic.

KEY QUESTION: the paper's chi in X_N^- are characters modulo N=2p EXTENDED BY ZERO
at nonunits (paper lines 232, 729, 833-838).  Hence the paper's g_chi is
   g_chi^paper(s) = L'/L(1/2+s, chi mod N) = g_chi^prim(s) + e_chi(1/2+s),
   e_chi(u) = sum_{p|N, p nmid d_chi} chi*(p) log p / (p^u - chi*(p))
(= 2-adic Euler factor; d_chi = 97 for all odd chi since 97 prime, so only p=2).
The project's ll_core.g_chi computes the PRIMITIVE mod-97 log-derivative.
This script computes both P's, D_N, and the explicit 2-adic diagonal.
"""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
import ll_core as L

N = 194; p = 97; PHI = p-1  # phi(N)=96

def lam_table(nmax):
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= q
    return Lam

class Grid:
    def __init__(self, alpha=0.06, beta=0.125, T=10.0):
        self.alpha, self.beta, self.T = alpha, beta, T
        self.dt = alpha/2.0
        self.ts = np.arange(-T, T+self.dt/2, self.dt)
        self.sig = (alpha, beta)

def make_h(gr, w0=1.0):
    g = np.exp(-(gr.ts/w0)**2)
    h = [g, g]
    nrm = math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h))
    return [x/nrm for x in h], nrm

def Hv(gr, h, ns):
    ln = np.log(ns.astype(float)); out = np.zeros(len(ns), complex)
    for a, sig in enumerate(gr.sig):
        fac = np.conj(h[a])/(1+sig+1j*gr.ts)
        out += ns.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,gr.ts))*fac[None,:], gr.ts, axis=1)
    return out

def A_prim_and_E(gr, h, p=97):
    CHI, js = L.char_table(p); dt = gr.dt
    A = np.zeros(len(js), complex); E = np.zeros(len(js), complex)
    c2 = CHI[:, 1]           # chi(2): residue a=2 is index 1 of a=arange(1,p)
    log2 = math.log(2.0)
    for a, sig in enumerate(gr.sig):
        s = sig + 1j*gr.ts
        for i, t in enumerate(gr.ts):
            if h[a][i] == 0: continue
            wgt = dt*np.conj(h[a][i])/(1+s[i])
            A += wgt*L.g_chi(s[i], p, CHI)
            u = 0.5 + s[i]
            e = c2*log2*2.0**(-u)/(1.0 - c2*2.0**(-u))
            E += wgt*e
    return A, E, c2

def Dq(gr, h, N=194, nmax=3000):
    Lam = lam_table(nmax); ns = np.arange(2, nmax+1); lam = Lam[2:]
    keep = (lam>0) & (np.gcd(ns,N)==1); nsk, lamk = ns[keep], lam[keep]
    H = Hv(gr, h, nsk)
    return float(np.sum(lamk**2/nsk*np.abs(H)**2)), nsk, H

def model_all(gr, h, nmax=3000):
    """direct weighted double series with all n (primitive-character model), cross terms mod N."""
    Lam = lam_table(nmax); ns = np.arange(2,nmax+1); lam = Lam[2:]
    keep = lam>0; nsk, lamk = ns[keep], lam[keep]
    H = Hv(gr, h, nsk); a = (lamk/np.sqrt(nsk))*H
    Dpart = float(np.sum(np.abs(a)**2))
    idx = {int(n): i for i,n in enumerate(nsk)}
    ce = 0j; co = 0j; ncross = 0
    for i, m in enumerate(nsk):
        for k in range(1, 5):
            t1 = m - k*N
            if t1 in idx: ce += a[i]*np.conj(a[idx[t1]]); ncross += 1
            t2 = k*N - m
            if t2 in idx: co += a[i]*np.conj(a[idx[t2]]); ncross += 1
    return dict(Dpart_all=Dpart, cross_eq=2*float(ce.real), cross_opp=-float(co.real),
                model_all=Dpart+2*float(ce.real)-float(co.real), ncross=ncross), nsk, H

def two_adic_diag(gr, h, N=194):
    """explicit sum over prime powers n=2^k (and 97^k) of Lambda^2/n |H(n)|^2."""
    out = {}
    for q in (2, 97):
        tot = 0.0; terms=[]
        pk = q
        while pk <= 3000:
            H = Hv(gr, h, np.array([pk]))[0]
            term = (math.log(q)**2/pk)*abs(H)**2
            tot += term; terms.append((pk, term)); pk *= q
        out[q] = dict(total=tot, terms=terms)
    return out

if __name__ == "__main__":
    t0=time.time()
    gr = Grid(); h, nrm = make_h(gr)
    A, E, c2 = A_prim_and_E(gr, h)
    P_prim = float(2.0/PHI*np.sum(np.abs(A)**2))
    P_paper = float(2.0/PHI*np.sum(np.abs(A+E)**2))
    Dn, nsk, H = Dq(gr, h)
    mall, nsk2, H2 = model_all(gr, h)
    tad = two_adic_diag(gr, h)
    rec = dict(alpha=gr.alpha, dt=gr.dt, nt=len(gr.ts), norm_check=float(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)),
               P_primitive=P_prim, P_paper_imprimitive=P_paper,
               DeltaP_paper_minus_prim=P_paper-P_prim,
               D_N=Dn, model_all=mall,
               Z_report_prim_minus_D=P_prim-Dn,
               Z_paper_minus_D=P_paper-Dn,
               prim_model_defect=P_prim-mall['model_all'],
               even_diag_2=tad[2]['total'], diag_97=tad[97]['total'],
               model_all_minus_D=mall['model_all']-Dn,
               two_adic_terms=tad[2]['terms'],
               sec=time.time()-t0)
    print(json.dumps(rec, indent=1, default=float))
    json.dump(rec, open(os.path.join(ROOT,'rig','s2','diag.json'),'w'), indent=1, default=float)
