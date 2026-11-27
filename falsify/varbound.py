
"""falsify/varbound.py -- variational lower bounds for ||T_N|| via the P_N Gram structure.

Rigorous inequality used:  ||T|| >= ||P|| - ||W||  (W = D+K),  and  ||T|| >= ||T v|| for ||v||=1.
All quantities are for the DISCRETE operator on the two-line grid (see routeb/toperator.py).
"""
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as lc
import toperator as to

def lanczos_top(matvec, n, niter=300, seed=5, want_vec=True, tol=1e-13):
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(n) + 1j*rng.standard_normal(n); v /= np.linalg.norm(v)
    V = np.zeros((niter, n), dtype=np.complex128); V[0] = v
    H = np.zeros((niter, niter), dtype=np.complex128); nb = 0
    for j in range(niter):
        aw = matvec(V[j])
        H[:j+1, j] = V[:j+1].conj() @ aw
        H[j, :j+1] = np.conj(H[:j+1, j])
        w = aw - H[:j+1, j] @ V[:j+1]
        for _ in range(2):
            w = w - (V[:j+1].conj() @ w) @ V[:j+1]
        b = np.linalg.norm(w); nb = j+1
        if b < tol*max(1e-30, abs(H[j,j])) or j == niter-1: break
        V[j+1] = w/b
    Hk = 0.5*(H[:nb,:nb] + H[:nb,:nb].conj().T)
    ev, U = np.linalg.eigh(Hk)
    top = float(ev[-1])
    vec = (V[:nb].T @ U[:,-1]) if want_vec else None
    if vec is not None:
        vec = vec/np.linalg.norm(vec)
    return top, vec, nb, ev

def analyze(alpha, T=20.0, dt=None, N=194, verbose=True):
    dt = dt or alpha/2
    t0=time.time()
    op = to.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    op.A = op.A_matrix()
    A = op.A; phi = op.p-1; M = op.M; n = op.Mtot
    dt_ = op.dt
    def Pv(v): return (2.0/phi)*(A.T @ (A.conj() @ v))
    def Dv(v):
        out = np.zeros(n, dtype=np.complex128); vv = v.reshape(2,M); d=op.d
        for a in (0,1):
            for b in (0,1):
                wb = np.conj(d[b*M:(b+1)*M])*vv[b]
                out[a*M:(a+1)*M] += d[a*M:(a+1)*M]*op._conv(op.Dsym[(a,b)], wb)
        return out
    def Kv(v):
        out = np.zeros(n, dtype=np.complex128); vv = v.reshape(2,M)
        d=op.d; X1v=op.X1s; dX1=d*X1v
        for a in (0,1):
            for b in (0,1):
                wb = np.conj(d[b*M:(b+1)*M])*np.conj(X1v[b*M:(b+1)*M])*vv[b]
                out[a*M:(a+1)*M] += dX1[a*M:(a+1)*M]*op._conv(op.Ksym[(a,b)], wb)
        return out
    def Tv(v): return op.dt*(Pv(v)-Dv(v)-Kv(v))
    # sanity: Tv vs op.matvec
    rng = np.random.default_rng(1); rv = rng.standard_normal(n)+1j*rng.standard_normal(n)
    err = np.linalg.norm(Tv(rv)-op.matvec(rv))/np.linalg.norm(op.matvec(rv))
    # P spectrum from 48x48 Gram
    G = A.conj() @ A.T
    evG = np.linalg.eigvalsh(G)
    normP = (2.0/phi)*evG[-1]
    evG2, UG = np.linalg.eigh(G)
    vP = A.T @ UG[:,-1]; vP = vP/np.linalg.norm(vP)
    qP = float(np.vdot(vP, Pv(vP)).real)
    # W = D+K part: <vP, W vP> via decomposition
    qD = float(np.vdot(vP, Dv(vP)).real)
    qK = float(np.vdot(vP, Kv(vP)).real)
    qT = float(np.vdot(vP, Tv(vP)).real)
    LB_varP = abs(qT)
    LB_normP = float(np.linalg.norm(Tv(vP)))
    # T norm & vector
    thT, vT, nbT, evT = lanczos_top(Tv, n)
    LB_T = float(np.linalg.norm(Tv(vT)))
    # W norm
    thW, vW, nbW, evW = lanczos_top(lambda v: Dv(v)+Kv(v), n, want_vec=False)
    # subspace: vP, vT, top few P eigenvectors
    extra = []
    for k in range(1, min(6, len(evG2))):
        vk = A.T @ UG[:,-1-k]; nk = np.linalg.norm(vk)
        if nk > 1e-12: extra.append(vk/nk)
    Vs = [vP, vT] + extra
    V = np.stack(Vs, axis=1)
    Q, _ = np.linalg.qr(V)
    TV = np.stack([Tv(Q[:,i]) for i in range(Q.shape[1])], axis=1)
    B = Q.conj().T @ TV
    B = 0.5*(B+B.conj().T)
    evB = np.linalg.eigvalsh(B)
    LB_sub = float(np.max(np.abs(evB)))
    res = dict(alpha=alpha, T=T, dt=dt, N=N, M=M, n=n,
               normP=float(normP), normW=float(thW), normT=float(thT),
               qP=qP, qD=qD, qK=qK, qW=float(qD+qK), qT=qT,
               LBvarP=LB_varP, LBnormP=LB_normP, LBT=LB_T, LBsub=LB_sub,
               LB_PminusW=float(normP-thW), Tv_err=float(err),
               iters=dict(T=int(nbT), W=int(nbW)), evP_top=[float(x) for x in np.sort(evG2)[::-1][:6]])
    if verbose:
        print(f"a={alpha} T={T} N={N} n={n}: ||P||={normP:.5f} ||W||={thW:.5f} ||T||={thT:.5f} "
              f"| ||P||-||W||={normP-thW:+.5f}", flush=True)
        print(f"    h_P=<P>={qP:.5f} <D>={qD:+.5f} <K>={qK:+.5f} <W>={qD+qK:+.5f} <T>={qT:+.5f} "
              f"| LBvar={LB_varP:.5f} LBnorm={LB_normP:.5f} LB_T={LB_T:.5f} LBsub={LB_sub:.5f} "
              f"||T||/||P||={thT/normP:.4f}  Tv_err={err:.1e}", flush=True)
    return res

if __name__ == "__main__":
    out=[]
    for alpha in [0.04, 0.06, 0.08, 0.10]:
        out.append(analyze(alpha, T=20.0))
        json.dump(out, open(os.path.join(ROOT,'falsify','varbound.json'),'w'), indent=1)
    print("DONE")