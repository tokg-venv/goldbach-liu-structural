
"""falsify/hnbound2.py -- CORRECT Hardy-space (H_N) operator norm lower bound for T_N.

H^2(S_N) parametrisation (route-a riesz.py, verified):
    h = U_H psi,  (U_H psi)(s) = (1/sqrt(2 pi)) Int psi(tau) e^{s tau} dtau,
    w_H(tau) = e^{2 alpha tau} + e^{2 beta tau},   ||h||^2_{H_N} = Int |psi|^2 w_H dtau,
    h_alpha(t) = F^{-1}[psi e^{alpha .}],  h_beta(t) = F^{-1}[psi e^{beta .}],
 i.e. in t-Fourier:  hhat_beta(xi) = e^{Delta xi} hhat_alpha(xi),  Delta = beta-alpha,
    ||h||^2 = Int |hhat_alpha|^2 (1+e^{2 Delta xi}) dxi / (2 pi).
Discrete: parametrise h by fhat (M-vector, alpha-line Fourier coefficients), F = multiplier e^{Delta xi}.
    h = S f,  S f = (f, F f),  f = ifft(fhat),   ||h||^2 = dt * sum |h_k|^2 = dt * sum |u|^2
    with u := sqrt(W) fhat,  W = (1+E^2)/M.
The operator C : u -> T h (on the 2M t-grid) satisfies  ||C u||/||u|| = ||T h||_{L^2}/||h||_{L^2};
its norm equals ||T_N||_{H_N} (given T_N maps H_N into H_N, so the image L^2 norm = H_N norm).
We compute ||C||^2 = lambda_max(C^H C) by Lanczos (B Hermitian PSD).
"""
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import toperator as TO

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
    ev, U = np.linalg.eigh(Hk)
    vec = V[:nb].T @ U[:,-1]; vec = vec/np.linalg.norm(vec)
    return float(ev[-1]), vec, nb, ev

def analyze(alpha, T=20.0, N=194, niter=300, verbose=True, dt=None):
    t0 = time.time()
    dt = dt or alpha/2.0
    op = TO.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    op.A = op.A_matrix()
    M = op.M; n = op.Mtot; Delta = op.beta-op.alpha
    xi = 2*np.pi*np.fft.fftfreq(M, d=dt)
    E = np.exp(Delta*xi)
    Wt = (1.0+E*E)/M
    sqW = np.sqrt(Wt)
    def S(fhat):
        f = np.fft.ifft(fhat); fb = np.fft.ifft(E*fhat)
        return np.concatenate([f, fb])
    def SH(w):
        wa = w[:M]; wb = w[M:]
        r = wa + np.fft.ifft(E*np.fft.fft(wb))
        return np.fft.fft(r)
    def applyC(v):
        h = S(v/sqW)
        return op.matvec(h)
    def applyCH(w):
        return SH(op.matvec(w))/(M*sqW)
    # --- adjoint consistency check
    rng = np.random.default_rng(5)
    u = rng.standard_normal(M)+1j*rng.standard_normal(M)
    w = rng.standard_normal(n)+1j*rng.standard_normal(n)
    lhs = np.vdot(w, applyC(u)); rhs = np.vdot(applyCH(w), u)
    adj_err = abs(lhs-rhs)/max(abs(lhs),1e-300)
    # --- B = C^H C norm^2
    lam, vec, nb, ev = lanczos_psd(lambda v: applyCH(applyC(v)), M, niter=niter)
    normHN = float(np.sqrt(max(lam,0.0)))
    # --- ||T||_{L^2} reference (Lanczos on T itself)
    l2, _, nb2, _ = lanczos_psd(lambda v: op.matvec(op.matvec(v)), n, niter=200)
    normL2 = float(np.sqrt(max(l2,0.0)))
    # --- properties of the optimal h
    fhat = vec/sqW
    h = S(fhat)
    hn = np.sqrt(dt*np.sum(np.abs(h)**2))
    h = h/hn
    g = op.matvec(h)
    gn = np.sqrt(dt*np.sum(np.abs(g)**2))
    # projection of g onto H_N (orthogonal projection onto graph(F))
    ga = np.fft.fft(g[:M]); gb = np.fft.fft(g[M:])
    fh = (ga + E*gb)/(1.0+E*E)
    f = np.fft.ifft(fh); fb = np.fft.ifft(E*fh)
    gp = np.concatenate([f, fb])
    gp = gp*np.sqrt((dt*np.sum(np.abs(g)**2))/(dt*np.sum(np.abs(gp)**2)))
    proj_res = float(np.sqrt(dt*np.sum(np.abs(g-gp)**2))/np.sqrt(dt*np.sum(np.abs(g)**2)))
    # L2 quadratic form of the same h (must be <= normL2^2)
    q = float(dt*np.vdot(h, g).real)   # <h,T h>_{L^2}, h normalized: <= ||T||_L2
    res = dict(alpha=alpha, T=T, N=N, M=M, dt=dt, Delta=float(Delta),
               normHN=normHN, normL2=normL2, ratio=normHN/normL2,
               lam=float(lam), l2=float(l2), adj_err=float(adj_err),
               niter=int(nb), niterL2=int(nb2),
               proj_residual=float(proj_res), quad=float(q),
               top_ev=[float(x) for x in np.sort(ev)[::-1][:6]])
    if verbose:
        print(f"a={alpha} T={T} N={N} M={M} dt={dt}: ||T||_HN={normHN:.6f}  ||T||_L2={normL2:.6f}  "
              f"ratio={normHN/normL2:.4f}  [iters {nb}]", flush=True)
        print(f"    adjoint err={adj_err:.1e}  projection residual of image={proj_res:.3e}  "
              f"<h,Th>={q:.6f} (<= ||T||_L2={normL2:.6f})  {time.time()-t0:.0f}s", flush=True)
    return res

if __name__ == "__main__":
    out=[]
    alpha = float(sys.argv[1]) if len(sys.argv)>1 else None
    if alpha is not None:
        out.append(analyze(alpha)); 
    else:
        for a in (0.10, 0.08, 0.06, 0.04):
            out.append(analyze(a))
            json.dump(out, open(os.path.join(ROOT,'falsify','hnbound2.json'),'w'), indent=1)
    json.dump(out, open(os.path.join(ROOT,'falsify','hnbound2.json'),'w'), indent=1)
    print("DONE")