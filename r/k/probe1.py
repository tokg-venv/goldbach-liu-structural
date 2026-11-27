
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.abspath('r/a'))
import lib_k as K
import ll_core as LC

def Mt_grid_sym(N, alpha, beta, T, dt, xis, symfun, extra=None):
    """M(xi,eta) = (1/2pi) sum_{c,d} L_a @ (S[rho][idx] @ R_b), S from symfun(rho, lags)."""
    M = int(round(2*T/dt)) + 1
    ts = -T + dt*np.arange(M)
    lags = np.arange(-(M-1), M)*dt
    rhos = sorted({round(2*alpha,12), round(alpha+beta,12), round(2*beta,12)})
    syms = {rr: symfun(rr, lags) for rr in rhos}
    idx = np.arange(M)[:,None]-np.arange(M)[None,:]+(M-1)
    Dlist = [K.X1(s+1j*ts)/(1.0+s+1j*ts) for s in (alpha, beta)]
    ph = np.exp(1j*np.outer(ts, xis))
    Ls = [(dt*Dlist[c])[None,:]*np.conj(ph).T*np.exp((alpha,beta)[c]*xis)[:,None] for c in (0,1)]
    Rs = [(dt*np.conj(Dlist[c]))[:,None]*ph*np.exp((alpha,beta)[c]*xis)[None,:] for c in (0,1)]
    Mt = np.zeros((len(xis), len(xis)), np.complex128)
    for a in (0,1):
        for b in (0,1):
            rho = round((alpha,beta)[a]+(alpha,beta)[b], 12)
            Mt += Ls[a] @ (syms[rho][idx] @ Rs[b])
    return Mt/(2.0*math.pi), ts

def full_sym(N):
    return lambda rho, lags: K.ksymbol(rho, lags, N)

def load_psi(npz):
    z = np.load(npz, allow_pickle=True)
    xi = z['xi']; psi = z['psi']; N=int(z['N']); a=float(z['alpha']); b=float(z['beta'])
    n = len(xi)
    q, wq = np.polynomial.legendre.leggauss(n)
    A = np.vstack([np.ones(n), q]).T
    sol, res, *_ = np.linalg.lstsq(A, xi, rcond=None)
    center, delta = sol
    err = np.max(np.abs(center+delta*q - xi))
    w = wq*delta
    return dict(xi=xi, psi=psi, w=w, N=N, alpha=a, beta=b, center=center, delta=delta, map_err=err)

if __name__ == "__main__":
    p = load_psi('r/a/best_194_0.06.npz')
    print('psi load: center=%.6f delta=%.6f map_err=%.2e' % (p['center'], p['delta'], p['map_err']), flush=True)
    N=p['N']; alpha=p['alpha']; beta=p['beta']; xi=p['xi']; psi=p['psi']; w=p['w']
    E = np.exp(2*alpha*xi)+np.exp(2*beta*xi)
    nrm = np.sum(w*E*np.abs(psi)**2)
    print('analytic norm =', nrm, ' lam saved =', float(np.load('r/a/best_194_0.06.npz')['lam']), flush=True)
    for T,dt in [(10,0.02),(14,0.018),(18,0.014)]:
        t0=time.time()
        Mt,_ = Mt_grid_sym(N, alpha, beta, T, dt, xi, full_sym(N))
        Q = np.sum((w[:,None]*np.conj(psi)[:,None])*Mt*(w[None,:]*psi[None,:]))
        print(f'T={T} dt={dt} M={int(round(2*T/dt))+1}: <K> = {Q.real:+.6e}  lam = {Q.real/nrm:+.6e}  [{time.time()-t0:.1f}s]', flush=True)
