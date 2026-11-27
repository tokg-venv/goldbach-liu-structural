
"""falsify/hnbound.py -- lower bound for the Hardy-space operator norm ||T_N||_{H_N}.

H^2(S) representation (paper Lemma 5.2 / route-a riesz.py):
   h(s) = (1/sqrt(2pi)) Int psi(tau) e^{s tau} dtau  ==>  hhat_beta(xi) = e^{Delta xi} hhat_alpha(xi),
   ||h||_{H_N}^2 = Int |hhat_alpha(xi)|^2 (1+e^{2 Delta xi}) dxi   (= L^2 norm on the two lines),
   Delta = beta-alpha.
For h in H_N:  ||T_N||_{H_N} >= |<h, T_N h>| / ||h||^2  (given the paper's claim T_N: H_N -> H_N).
We build h as the H_N-projection of the top eigenvector of P_N (and of random H_N vectors).
"""
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'falsify'))
import numpy as np
import toperator as TO

def analyze(alpha, T=20.0, N=194, niter=300):
    dt = alpha/2.0
    op = TO.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    op.A = op.A_matrix()
    A = op.A; phi = op.p-1; M = op.M; n = op.Mtot; Delta = op.beta-op.alpha
    def Pv(v): return (2.0/phi)*(A.T @ (A.conj() @ v))
    # top eigenvector of P
    G = A.conj() @ A.T
    evG, UG = np.linalg.eigh(G)
    vP = A.T @ UG[:,-1]; vP = vP/np.linalg.norm(vP)
    freqs = np.fft.fftfreq(M, d=dt); xi = 2*np.pi*freqs
    F = np.exp(Delta*xi)
    def project_HN(v):
        g = v.reshape(2,M)
        ga = np.fft.fft(g[0]); gb = np.fft.fft(g[1])
        fh = (ga + F*gb)/(1.0+F*F)
        f = np.fft.ifft(fh)
        h_a = f; h_b = np.fft.ifft(F*fh)
        return np.concatenate([h_a,h_b])
    def HNnorm(v):
        g = v.reshape(2,M)
        return np.sqrt(dt*(np.sum(np.abs(g[0])**2)+np.sum(np.abs(g[1])**2)))
    res = dict(alpha=alpha, T=T, N=N, M=M, dt=dt)
    # H_N quadratic form on the projection of vP
    h = project_HN(vP); h = h/HNnorm(h)
    Th = op.matvec(h)
    q = np.vdot(h, Th).real
    res['q_HN_vP'] = float(q)
    res['ratio_vP'] = float(q/op.matvec.__self__ and 0) if False else None
    # random H_N vectors: q and norm of Th restricted to H_N
    rng = np.random.default_rng(7)
    qs = []
    for _ in range(6):
        g = project_HN(rng.standard_normal(n)+1j*rng.standard_normal(n))
        g = g/HNnorm(g)
        qs.append(float(np.vdot(g, op.matvec(g)).real))
    res['q_HN_random'] = qs
    # projection of Th onto H_N and its norm (a stronger lower bound if T maps H_N->H_N)
    Th_h = project_HN(Th)
    res['proj_Th_norm'] = float(HNnorm(Th_h))
    res['Th_norm'] = float(HNnorm(Th))
    # global: sup over H_N of ||P_HN T P_HN|| via Lanczos on the projected operator (dimension 2M)
    def Tv_HN(v):
        return project_HN(op.matvec(project_HN(v)))
    # NOTE: projection is not unitary; use the induced operator on the alpha-line parametrisation instead
    def matvec_alpha(f):   # f: alpha-trace (M,), returns alpha-trace of P_HN T h
        h = np.concatenate([f, np.fft.ifft(F*np.fft.fft(f))])
        Th = op.matvec(h)
        Thp = project_HN(Th)
        fh = np.fft.fft(Thp[:M])
        # represent via alpha trace; H_N norm weight: ||h||^2 = Int |fhat|^2(1+F^2)
        return fh
    # power iteration on the weighted operator B = A^H A with weight (1+F^2), in Fourier basis
    def apply_B(fh):
        # fh is Fourier transform of alpha-trace
        f = np.fft.ifft(fh)
        g = matvec_alpha(f)
        return np.conj(g)*0 + g   # returns fft of alpha trace of image
    # measure: ||P_HN T h||_{H_N} / ||h||_{H_N} via power iteration on weighted Gram
    v = rng.standard_normal(M)+1j*rng.standard_normal(M)
    v = v/np.linalg.norm(v)
    best = 0.0
    for it in range(80):
        vh = np.fft.fft(v)
        w_ = matvec_alpha(v)          # fft of alpha-trace of projected image
        # H_N inner product on traces: <g,h>_HN = Int conj(ghat) hhat (1+F^2) / (2pi?) -> discrete: sum conj(g)*h*(1+F^2)
        wn = np.sum((np.abs(w_)**2)*(1.0+F*F))
        vn = np.sum((np.abs(vh)**2)*(1.0+F*F))
        lam = np.sqrt(wn/vn)
        best = max(best, lam)
        v = np.fft.ifft(w_)
        v = v/np.linalg.norm(v)
    res['norm_HN_power'] = float(best)
    print(f"a={alpha} T={T} N={N} M={M} dt={dt}", flush=True)
    print(f"   <h,T h>/||h||^2 on H_N-projection of P-top vec: {q:+.6f}", flush=True)
    print(f"   random H_N quadratic forms: {['%.4f'%x for x in qs]}", flush=True)
    print(f"   ||Th||_HN = {res['Th_norm']:.4f}  ||P_HN Th||_HN = {res['proj_Th_norm']:.4f}", flush=True)
    print(f"   power-iteration estimate of ||P_HN T P_HN||_HN = {best:.4f}", flush=True)
    return res

if __name__ == "__main__":
    out=[]
    for alpha in (0.10, 0.04):
        out.append(analyze(alpha))
    json.dump(out, open(os.path.join(ROOT,'falsify','hnbound.json'),'w'), indent=1)
    print("DONE")
