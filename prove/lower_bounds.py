
"""prove/lower_bounds.py -- analytic-estimate diagnostics for ||P_N||, ||D+K||, ||T_N||.

Computes (for N=194, T=20, dt=alpha/2):
 (A) exact P-Norm = (2/phi) lambda_max(G), G_chi psi = <a_chi,a_psi>,  a_chi = g_chi(s)/(1+s)
     - explicit test-vector (Rayleigh) lower bounds in character space: all-ones, random, top-eigenvector
     - diagonal / Gershgorin bounds; effective rank; character-space alignment |c_chi|
 (B) Schur test bound for W = D+K:  K^W_ab(i,j) = d_a(i) conj(d_b(j)) [ D_rho(i-j) + X1_a(i) conj(X1_b(j)) K_rho(i-j) ]
     row sums R_i = dt sum_j |K^W(i,j)| ;  ||W|| <= max_i R_i  (Schur, W Hermitian)
     also block-wise Schur: S_ab = max row-sum of block; ||W|| <= ||(S_ab)||_2
     compare with exact ||W|| (Lanczos) and with ||P||.
 (C) quadratic-form decomposition on explicit smooth test vectors:
     <P>, <D>, <K>, <W>, <T>  -- shows the 1/alpha-size cancellation on smooth directions.
"""
import sys, os, math, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as L
import toperator as TO

def lanczos_top(matvec, n, niter=250, seed=5):
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(n) + 1j*rng.standard_normal(n); v /= np.linalg.norm(v)
    V = np.zeros((niter, n), dtype=np.complex128); V[0] = v
    H = np.zeros((niter, niter), dtype=np.complex128); nb = 0
    for j in range(niter):
        aw = matvec(V[j]); H[:j+1, j] = V[:j+1].conj() @ aw; H[j, :j+1] = np.conj(H[:j+1, j])
        w = aw - H[:j+1, j] @ V[:j+1]
        for _ in range(2): w = w - (V[:j+1].conj() @ w) @ V[:j+1]
        b = np.linalg.norm(w); nb = j+1
        if b < 1e-13*max(1e-30, abs(H[j,j])) or j == niter-1: break
        V[j+1] = w/b
    Hk = 0.5*(H[:nb,:nb]+H[:nb,:nb].conj().T); ev = np.linalg.eigvalsh(Hk)
    return float(ev[-1]), nb

def analyze(alpha, T=20.0, N=194, niter=250, verbose=True):
    dt = alpha/2.0
    t0 = time.time()
    op = TO.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt); op.A = op.A_matrix()
    A = op.A; phi = op.p-1; M = op.M; n = op.Mtot
    d = op.d; X1 = op.X1s; lags = op.lags
    # ---------------- (A) P norm and its explicit-vector bounds
    G = A.conj() @ A.T
    evG, UG = np.linalg.eigh(G)
    normP = (2.0/phi)*evG[-1]
    nch = op.nch
    u_ones = np.ones(nch)/np.sqrt(nch)
    q_ones = float(np.vdot(u_ones, G @ u_ones).real)
    rng = np.random.default_rng(3)
    ur = rng.standard_normal(nch)+1j*rng.standard_normal(nch); ur/=np.linalg.norm(ur)
    q_rand = float(np.vdot(ur, G @ ur).real)
    q_top = float(evG[-1])
    # structure of top eigenvector: all phases aligned?
    c = UG[:,-1]
    align = abs(np.sum(c))/np.sqrt(len(c))          # 1 if all phases equal
    diag = np.real(np.diag(G))
    trG = float(np.sum(diag))
    gersh = float(np.max(diag + np.sum(np.abs(G), axis=1) - np.abs(diag)))
    # ---------------- (B) block kernels and Schur bounds
    rhos = op.rhos
    # build block-wise absolute row sums
    Sblock = np.zeros((2,2))
    Rall = []
    for a in (0,1):
        Ra = np.zeros(M)
        for b in (0,1):
            key = (a,b); Dm = op.Dsym[key]; Km = op.Ksym[key]
            # M x M matrix Q[i,j] = conj(d_b(j)) * [ D(i-j) + X1_a(i) conj(X1_b(j)) K(i-j) ]
            idx = (np.arange(M)[:,None] - np.arange(M)[None,:]) + (M-1)
            Dh = Dm[idx]
            Kh = Km[idx]
            db = np.conj(d[b*M:(b+1)*M])
            x1a = X1[a*M:(a+1)*M]; x1b = np.conj(X1[b*M:(b+1)*M])
            Q = db[None,:]*(Dh + x1a[:,None]*x1b[None,:]*Kh)
            rows = np.sum(np.abs(Q), axis=1)*dt*abs(d[a*M:(a+1)*M]) if False else np.sum(np.abs(Q), axis=1)*dt
            rows = rows*np.abs(d[a*M:(a+1)*M])
            Sblock[a,b] = float(np.max(rows))
            Ra = np.maximum(Ra, rows)
            Rall.append(np.max(rows))
        # accumulate across b for the true row sum of the full block row
    # true row sums of W (sum over both b, per a)
    rowsum = np.zeros(2*M)
    for a in (0,1):
        acc = np.zeros(M)
        for b in (0,1):
            key = (a,b); Dm = op.Dsym[key]; Km = op.Ksym[key]
            idx = (np.arange(M)[:,None] - np.arange(M)[None,:]) + (M-1)
            Dh = Dm[idx]; Kh = Km[idx]
            db = np.conj(d[b*M:(b+1)*M]); x1a = X1[a*M:(a+1)*M]; x1b = np.conj(X1[b*M:(b+1)*M])
            Q = db[None,:]*(Dh + x1a[:,None]*x1b[None,:]*Kh)
            acc += np.sum(np.abs(Q), axis=1)*dt
        rowsum[a*M:(a+1)*M] = acc*np.abs(d[a*M:(a+1)*M])
    schur = float(np.max(rowsum))
    Sbl = np.array([[Sblock[0,0], Sblock[0,1]],[Sblock[1,0], Sblock[1,1]]])
    schur_block = float(np.linalg.norm(Sbl, 2))
    # exact ||W|| via Lanczos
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
    Wtop, _ = lanczos_top(lambda v: Dv(v)+Kv(v), n, niter=niter)
    Ttop, _ = lanczos_top(lambda v: op.matvec(v), n, niter=niter)
    # ---------------- (C) smooth test-vector decomposition
    tvec = op.t
    smooth = {}
    for w0 in (1.0, 2.0):
        h = np.exp(-(tvec/w0)**2).astype(np.complex128); h = np.concatenate([h,h]); h/=np.sqrt(dt*np.sum(np.abs(h)**2))
        Ph = A.conj().T @ (A.conj() @ h)  # not needed; use formula
        qP = float((2.0/phi)*np.sum(np.abs(A.conj() @ h)**2)*dt)
        qD = float(np.vdot(h, Dv(h)).real*dt)   # note Dv returns kernel-matrix part; physical <D> = dt*<h,Dv h>
        qK = float(np.vdot(h, Kv(h)).real*dt)
        qT = float(np.vdot(h, op.matvec(h)).real)
        smooth[f'gauss{w0:g}'] = dict(qP=qP, qD=qD, qK=qK, qW=qD+qK, qT=qT)
    res = dict(alpha=alpha, T=T, N=N, M=M, dt=dt, n=n,
               normP=float(normP), normW=float(Wtop), normT=float(Ttop),
               P_minus_W=float(normP-Wtop), ratio_W_P=float(Wtop/normP),
               rayleigh_ones=float((2.0/phi)*q_ones), rayleigh_ones_frac=float((2.0/phi)*q_ones/normP),
               rayleigh_rand=float((2.0/phi)*q_rand), rayleigh_rand_frac=float((2.0/phi)*q_rand/normP),
               trP=float((2.0/phi)*trG), avg_eig=float((2.0/phi)*trG/nch),
               gersh_bound=float((2.0/phi)*gersh), align=float(align),
               schur_full=schur, schur_frac=float(schur/normP), schur_block=schur_block,
               schur_block_frac=float(schur_block/normP),
               Sblock=Sbl.tolist(), smooth=smooth)
    if verbose:
        print(f"a={alpha} N={N} T={T} dt={dt} M={M}: ||P||={normP:.5f} ||W||={Wtop:.5f} ||T||={Ttop:.5f}", flush=True)
        print(f"   P-explicit: ones={(2.0/phi)*q_ones:.4f} ({100*(2.0/phi)*q_ones/normP:.1f}% of lmax)  "
              f"rand={(2.0/phi)*q_rand:.4f} ({100*(2.0/phi)*q_rand/normP:.1f}%)  trP/nch={(2.0/phi)*trG/nch:.4f}  align={align:.3f}", flush=True)
        print(f"   Schur: full={schur:.4f} ({100*schur/normP:.1f}% of ||P||)  block={schur_block:.4f} ({100*schur_block/normP:.1f}%)  exact ||W||={Wtop:.4f} ({100*Wtop/normP:.1f}%)", flush=True)
        print(f"   smooth: " + "  ".join(f"{k}: P={v['qP']:+.4f} D={v['qD']:+.4f} K={v['qK']:+.4f} T={v['qT']:+.4f}" for k,v in smooth.items()), flush=True)
    return res

if __name__ == "__main__":
    out=[]
    for alpha in (0.10, 0.08, 0.06, 0.04):
        out.append(analyze(alpha))
        json.dump(out, open(os.path.join(ROOT,'prove','lower_bounds.json'),'w'), indent=1)
    print("DONE")