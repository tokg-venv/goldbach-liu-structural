
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as L
import toperator as TO

def lam_upto(nmax):
    Lam = np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk = int(q); lq = math.log(q)
        while pk <= nmax:
            Lam[pk] = lq; pk *= int(q)
    return Lam

def run(alpha, beta, w0=1.0, T=20.0, N=194, dt=0.05, nmax=6000):
    op = TO.Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt); op.A = op.A_matrix()
    A = op.A; phi = op.p-1; M = op.M; d = op.d; X1 = op.X1s; n = op.Mtot
    t = op.t; h1 = np.exp(-(t/w0)**2); h = np.concatenate([h1,h1])
    hH2 = dt*np.sum(np.abs(h)**2)
    QP_op = (2.0/phi)*np.sum(np.abs(A @ h)**2)*dt**2/hH2
    def Dv(v):
        out = np.zeros(n, dtype=np.complex128); vv = v.reshape(2,M)
        for a in (0,1):
            for b in (0,1):
                wb = np.conj(d[b*M:(b+1)*M])*vv[b]
                out[a*M:(a+1)*M] += d[a*M:(a+1)*M]*op._conv(op.Dsym[(a,b)], wb)
        return out
    QD_op = dt*dt*np.real(np.vdot(h, Dv(h)))/hH2    # corrected scale
    Lam = lam_upto(nmax); ns = np.arange(2, nmax+1); lam = Lam[2:nmax+1]; ln = np.log(ns)
    Hs = np.zeros(len(ns), dtype=complex)
    for i0 in range(0, len(ns), 500):
        sl = slice(i0, min(i0+500, len(ns)))
        E = np.exp(-1j*np.outer(ln[sl], t))
        for sig in (alpha, beta):
            fac = h1/(1+sig+1j*t)
            Hs[sl] += (ns[sl]**(-sig))*(E @ fac)*dt
    CHI, js = L.char_table(op.p)
    idx = (ns % op.p) - 1
    use = (idx >= 0) & (lam > 0) & (np.gcd(ns, N) == 1)
    A_lead = -(((lam[use]/np.sqrt(ns[use]))*Hs[use])[None, :] @ CHI[:, idx[use]].T)
    QP_lead = (2.0/phi)*np.sum(np.abs(A_lead)**2)/hH2
    QD_form = np.sum(lam[use]**2/ns[use]*np.abs(Hs[use])**2)/hH2
    A_op = dt*(A @ h)
    cN = use & (ns <= N)
    A_leadN = -(((lam[cN]/np.sqrt(ns[cN]))*Hs[cN])[None, :] @ CHI[:, idx[cN]].T)
    corr = abs(np.vdot(A_op, A_leadN))/np.linalg.norm(A_op)/max(np.linalg.norm(A_leadN),1e-30)
    print(f"alpha={alpha} beta={beta} w0={w0} dt={dt}: <P>true={QP_op:.6f}  <P>Dirichlet={QP_lead:.6f}  <D>true={QD_op:.6f}  <D>form={QD_form:.6f}  per-chi corr={corr:.4f}", flush=True)

if __name__ == "__main__":
    run(0.60, 0.90, w0=1.0, dt=0.15, T=20.0)   # Re s > 1/2 : Dirichlet series CONVERGES
    run(0.10, 0.125, w0=1.0, dt=0.05, T=20.0)  # control: paper strip (divergent)
    print("DONE")
