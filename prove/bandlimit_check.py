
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

def run(alpha=0.06, T=20.0, N=194, w0=2.0, t0=0.0, nmax=6000):
    dt = alpha/2.0
    op = TO.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt); op.A = op.A_matrix()
    A = op.A; phi = op.p-1; M = op.M; d = op.d; X1 = op.X1s; n = op.Mtot
    t = op.t
    h1 = np.exp(-((t-t0)/w0)**2); h = np.concatenate([h1, h1])
    hH2 = dt*np.sum(np.abs(h)**2)
    QP_op = (2.0/phi)*np.sum(np.abs(A @ h)**2)*dt**2/hH2
    def Dv(v):
        out = np.zeros(n, dtype=np.complex128); vv = v.reshape(2,M)
        for a in (0,1):
            for b in (0,1):
                wb = np.conj(d[b*M:(b+1)*M])*vv[b]
                out[a*M:(a+1)*M] += d[a*M:(a+1)*M]*op._conv(op.Dsym[(a,b)], wb)
        return out
    def Kv(v):
        out = np.zeros(n, dtype=np.complex128); vv = v.reshape(2,M); dX1 = d*X1
        for a in (0,1):
            for b in (0,1):
                wb = np.conj(d[b*M:(b+1)*M])*np.conj(X1[b*M:(b+1)*M])*vv[b]
                out[a*M:(a+1)*M] += dX1[a*M:(a+1)*M]*op._conv(op.Ksym[(a,b)], wb)
        return out
    QD_op = dt*np.real(np.vdot(h, Dv(h)))/hH2
    QK_op = dt*np.real(np.vdot(h, Kv(h)))/hH2
    QT_op = dt*np.real(np.vdot(h, op.matvec(h)))/hH2
    Lam = lam_upto(nmax); ns = np.arange(2, nmax+1); lam = Lam[2:nmax+1]; ln = np.log(ns)
    Hs = np.zeros(len(ns), dtype=complex)
    for i0 in range(0, len(ns), 500):
        sl = slice(i0, min(i0+500, len(ns)))
        E = np.exp(-1j*np.outer(ln[sl], t))
        for sig in (alpha, 0.125):
            fac = h1/(1+sig+1j*t)
            Hs[sl] += (ns[sl]**(-sig))*(E @ fac)*dt
    CHI, js = L.char_table(op.p)
    idx = (ns % op.p) - 1
    use = (idx >= 0) & (lam > 0) & (np.gcd(ns, N) == 1)
    A_lead = -(((lam[use]/np.sqrt(ns[use]))*Hs[use])[None, :] @ CHI[:, idx[use]].T)
    QP_lead = (2.0/phi)*np.sum(np.abs(A_lead)**2)/hH2
    QD_form = np.sum(lam[use]**2/ns[use]*np.abs(Hs[use])**2)/hH2
    useN = use & (ns <= N)
    A_leadN = -(((lam[useN]/np.sqrt(ns[useN]))*Hs[useN])[None, :] @ CHI[:, idx[useN]].T)
    QP_leadN = (2.0/phi)*np.sum(np.abs(A_leadN)**2)/hH2
    A_op = dt*(A @ h)
    corr = abs(np.vdot(A_op, A_leadN))/np.linalg.norm(A_op)/max(np.linalg.norm(A_leadN),1e-30)
    print(f"a={alpha} N={N} T={T} w0={w0} t0={t0} dt={dt}: <P>op={QP_op:.6f} <P>lead(n<=N)={QP_leadN:.6f} <P>lead(n<=6000)={QP_lead:.6f}", flush=True)
    print(f"   <D>op={QD_op:.6f} <D>form={QD_form:.6f}  <K>op={QK_op:.6f}  <T>op={QT_op:.6f}  (P-D-K={QP_op-QD_op-QK_op:.6f})", flush=True)
    print(f"   per-chi A_op vs A_lead(n<=N): |corr|={corr:.4f}", flush=True)
    return dict(alpha=alpha,w0=w0,QP_op=float(QP_op),QP_leadN=float(QP_leadN),QP_lead=float(QP_lead),
                QD_op=float(QD_op),QD_form=float(QD_form),QK_op=float(QK_op),QT_op=float(QT_op),corr=float(corr))

if __name__ == "__main__":
    import json
    out=[]
    for w0 in (2.0, 1.0, 0.5):
        out.append(run(w0=w0))
    json.dump(out, open(os.path.join(ROOT,'prove','bandlimit_check.json'),'w'), indent=1)
    print("DONE")
