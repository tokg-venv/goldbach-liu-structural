
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import toperator as to

def lanczos_B(applyB, n, niter=200, seed=3):
    """largest eigenvalue of Hermitian PSD operator given matvec"""
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(n) + 1j*rng.standard_normal(n)
    v = v/np.linalg.norm(v)
    V = np.zeros((niter, n), dtype=np.complex128); V[0] = v
    H = np.zeros((niter, niter), dtype=np.complex128); nb=0
    for j in range(niter):
        aw = applyB(V[j])
        H[:j+1, j] = V[:j+1].conj() @ aw
        H[j, :j+1] = np.conj(H[:j+1, j])
        w = aw - H[:j+1, j] @ V[:j+1]
        for _ in range(2):
            w = w - (V[:j+1].conj() @ w) @ V[:j+1]
        b = np.linalg.norm(w); nb = j+1
        if b < 1e-13*max(1e-30, abs(H[j, j])) or j == niter-1:
            break
        V[j+1] = w/b
    ev = np.linalg.eigvalsh(0.5*(H[:nb,:nb]+H[:nb,:nb].conj().T))
    return float(ev[-1]), ev, nb

def analyze(alpha=0.10, T=20.0, dt=None, N=194):
    dt = dt or alpha/2
    op = to.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    op.A = op.A_matrix()
    M = op.M
    nrmT, ev, nb = to.lanczos_extreme(op, niter=250)
    print(f"\n### alpha={alpha} T={T} dt={dt} N={N} M={M} n={op.Mtot}: ||T||_L2={nrmT:.6f}", flush=True)
    res = dict(alpha=alpha,T=T,N=N,norm=nrmT)
    # ---- (1) quadratic forms on explicit smooth vectors
    t = op.t
    def qf(v):
        v = v/np.linalg.norm(v)
        return abs(np.vdot(v, op.matvec(v)))/1.0
    rows=[]
    for w0 in [1.0,2.0,4.0,8.0]:
        bump = np.exp(-(t/w0)**2).astype(np.complex128)
        v = np.concatenate([bump,bump])
        rows.append(('gauss w=%.0f'%w0, qf(v)))
    for k in [1,2,4,8]:
        v1 = np.exp(1j*np.pi*k*(t+T)/(2*T))
        v = np.concatenate([v1,v1])
        rows.append(('trig k=%d'%k, qf(v)))
    # Riesz-like: phase e^{i t log N} modulated by gaussian
    for w0 in [2.0,5.0]:
        v1 = np.exp(1j*t*np.log(N))*np.exp(-(t/w0)**2)
        v = np.concatenate([v1,v1])
        rows.append(('e^{it logN} gauss w=%.0f'%w0, qf(v)))
    print("  explicit smooth h: |<Th,h>|/||h||^2   (ratio to ||T||)")
    for name,val in rows:
        print(f"    {name:24s}: {val:10.6f}   {val/nrmT:8.4f}", flush=True)
    res['smooth'] = [(nm, float(v)) for nm,v in rows]
    # ---- (2) low-frequency restricted norm  ||P_K T P_K||
    freqs = np.fft.fftfreq(M)   # index -> fraction
    def proj(v, K):
        vv = v.reshape(2, M)
        F = np.fft.fft(vv, axis=1)
        mask = (np.abs(freqs*M) <= K)   # |j|<=K (cyclic)
        F[:, ~mask] = 0
        return np.fft.ifft(F, axis=1).reshape(-1)
    print("  low-frequency restricted norm ||P_K T P_K|| / ||T||_L2")
    for K in [1,2,4,8,16,32]:
        lam, ev2, nb2 = lanczos_B(lambda v: proj(op.matvec(proj(v,K)),K), op.Mtot, niter=200)
        print(f"    K={K:3d}: {np.sqrt(max(lam,0)):10.6f}  ratio={np.sqrt(max(lam,0))/nrmT:8.4f}", flush=True)
        res[f'restricted_K{K}'] = float(np.sqrt(max(lam,0)))
    # ---- (3) Hardy trace subspace H_N restriction
    Delta = op.beta - op.alpha
    xi = 2*np.pi*np.fft.fftfreq(M, d=dt)   # angular frequencies for t-grid
    phase = np.exp(1j*Delta*xi)
    def W(f):
        return np.fft.ifft(phase*np.fft.fft(f))
    Wh = lambda g: np.fft.ifft(np.conj(phase)*np.fft.fft(g))
    def S(f):
        return np.concatenate([f, W(f)])
    def SH(g):
        g2 = g.reshape(2,M)
        return g2[0] + Wh(g2[1])
    def applyB(f):
        g = op.matvec(S(f))
        g2 = op.matvec(g)
        return SH(g2)
    lamH, evH, nbH = lanczos_B(applyB, M, niter=250)
    nrmHN = np.sqrt(max(lamH,0))/np.sqrt(2.0)
    print(f"  Hardy-subspace restricted norm: ||T||_{{H_N}} ≈ {nrmHN:.6f}  (ratio to L2 {nrmHN/nrmT:.4f})", flush=True)
    res['normHN'] = float(nrmHN)
    # image check: does M map H_N into H_N?
    rng = np.random.default_rng(11)
    f = rng.standard_normal(M)+1j*rng.standard_normal(M)
    g = op.matvec(S(f)).reshape(2,M)
    rel = np.linalg.norm(g[1]-W(g[0]))/np.linalg.norm(g)
    print(f"  H_N image check: ||(Th)_beta - W(Th)_alpha||/||Th|| = {rel:.3e}", flush=True)
    res['HN_image_residual'] = float(rel)
    return res

if __name__ == "__main__":
    out=[]
    for alpha,T in [(0.10,20.0),(0.04,20.0)]:
        out.append(analyze(alpha,T))
    json.dump(out, open(os.path.join(ROOT,'routeb','step2_results.json'),'w'), indent=1)
    print("DONE")
