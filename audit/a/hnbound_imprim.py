# audit/a/hnbound_imprim.py -- ||T_N|| on the Hardy trace space H_N, old (prim) vs paper (imprim).
# Adapted from falsify/hnbound2.py (read-only copy into audit/a; same discretisation/parametrisation):
#   h = U_H psi,  hhat_beta = e^{Delta xi} hhat_alpha,  Delta = beta-alpha,
#   ||h||^2 = dt sum |h_k|^2,  parametrise by u = sqrt(W) fhat, W=(1+E^2)/M.
import sys, os, time, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import g_imprim as gi
import ll_core as lc
import toperator as TO

CHI, js = lc.char_table(97)

def lanczos_psd(applyB, n, niter=300, seed=11, tol=1e-13):
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(n) + 1j*rng.standard_normal(n); v /= np.linalg.norm(v)
    V = np.zeros((niter, n), dtype=np.complex128); V[0] = v
    H = np.zeros((niter, niter), dtype=np.complex128); nb = 0
    for j in range(niter):
        aw = applyB(V[j])
        H[:j+1, j] = V[:j+1].conj() @ aw
        H[j, :j+1] = np.conj(H[:j+1, j])
        w = aw - H[:j+1, j] @ V[:j+1]
        for _ in range(2):
            w = w - (V[:j+1].conj() @ w) @ V[:j+1]
        b = np.linalg.norm(w); nb = j+1
        if b < tol*max(1e-30, abs(H[j,j])) or j == niter-1: break
        V[j+1] = w/b
    Hk = 0.5*(H[:nb,:nb] + H[:nb,:nb].conj().T)
    ev = np.linalg.eigvalsh(Hk)
    return float(ev[-1]), nb, ev

def eval_conv(op, A, niter=300):
    op.A = A
    M = op.M; n = op.Mtot; Delta = op.beta-op.alpha
    xi = 2*np.pi*np.fft.fftfreq(M, d=op.dt)
    E = np.exp(Delta*xi)
    sqW = np.sqrt((1.0+E*E)/M)
    def S(fhat):
        return np.concatenate([np.fft.ifft(fhat), np.fft.ifft(E*fhat)])
    def SH(w):
        r = w[:M] + np.fft.ifft(E*np.fft.fft(w[M:]))
        return np.fft.fft(r)
    applyC = lambda v: op.matvec(S(v/sqW))
    applyCH = lambda w: SH(op.matvec(w))/(M*sqW)
    lam, nb, ev = lanczos_psd(lambda v: applyCH(applyC(v)), M, niter=niter)
    normHN = float(np.sqrt(max(lam,0.0)))
    l2, nb2, _ = lanczos_psd(lambda v: op.matvec(op.matvec(v)), n, niter=200)
    normL2 = float(np.sqrt(max(l2,0.0)))
    return normHN, normL2, nb, nb2

out=[]
for alpha in (0.10, 0.08, 0.06, 0.04):
    t0=time.time()
    op = TO.Op(N=194, alpha=alpha, beta=0.125, T=20.0, dt=alpha/2.0)
    s = op.s_grid()
    Aold = op.A_matrix()
    Anew = Aold + gi.e_chi_grid(s, CHI)/(1.0+s)[None, :]
    HN_o, L2_o, nb1, nb2 = eval_conv(op, Aold)
    HN_n, L2_n, nb3, nb4 = eval_conv(op, Anew)
    out.append(dict(alpha=alpha, hn_old=HN_o, hn_new=HN_n, l2_old=L2_o, l2_new=L2_n,
                    ratio_old=HN_o/L2_o, ratio_new=HN_n/L2_n, iters=[nb1,nb2,nb3,nb4]))
    print(f"alpha={alpha:5.2f}: ||T||_HN old={HN_o:.6f} new={HN_n:.6f} | "
          f"||T||_L2 old={L2_o:.6f} new={L2_n:.6f} | ratio old={HN_o/L2_o:.4f} new={HN_n/L2_n:.4f} "
          f"[{time.time()-t0:.0f}s]", flush=True)
    json.dump(out, open(os.path.join(HERE,'hnbound_imprim.json'),'w'), indent=1)
print("HN DONE")
