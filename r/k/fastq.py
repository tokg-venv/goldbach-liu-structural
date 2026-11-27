
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.abspath('r/a'))
import lib_k as K
import ll_core as LC

def Qquad(N, alpha, beta, T, dt, xi, wi, psi, symfun):
    """Q = sum_{c,d} dt^2 sum_{ij} conj(h_c[i]) D_c[i] sym_cd[i-j] conj(D_d[j]) h_d[j]."""
    M = int(round(2*T/dt)) + 1
    ts = -T + dt*np.arange(M)
    E = np.exp(1j*np.outer(ts, xi))
    hs = [(E*(wi*psi*np.exp((alpha,beta)[c]*xi))[None,:]).sum(axis=1)/math.sqrt(2*math.pi) for c in (0,1)]
    D = [K.X1(s+1j*ts)/(1.0+s+1j*ts) for s in (alpha,beta)]
    L = [np.conj(hs[c])*D[c] for c in (0,1)]
    R = [hs[c]*np.conj(D[c]) for c in (0,1)]
    lags = np.arange(-(M-1), M)*dt
    rhos = sorted({round(2*alpha,12), round(alpha+beta,12), round(2*beta,12)})
    syms = {rr: symfun(rr, lags) for rr in rhos}
    nfft = 2*M
    FL = [np.fft.fft(L[c], nfft) for c in (0,1)]
    FR = [np.fft.fft(R[c], nfft) for c in (0,1)]
    Q = 0.0+0j
    for a_ in (0,1):
        for b_ in (0,1):
            rho = round((alpha,beta)[a_]+(alpha,beta)[b_],12)
            C = np.fft.ifft(FL[a_]*np.conj(FR[b_]))
            corr = np.array([C[m % nfft] for m in range(-(M-1), M)])
            Q += dt*dt*np.sum(syms[rho]*corr)
    return Q

# --- check correlation convention on random data
M=9; rng=np.random.default_rng(1)
ha=rng.normal(size=M)+1j*rng.normal(size=M); hb=rng.normal(size=M)+1j*rng.normal(size=M)
direct=np.array([np.sum(np.conj(ha[max(0,-m):M-m+min(0,m)] )*0) for m in range(1)])  # placeholder
direct=[]
for m in range(-(M-1),M):
    j0=max(0,-m); j1=min(M,M-m)
    direct.append(np.sum(np.conj(ha[j0+m:j1+m])*hb[j0:j1]))
nfft=2*M
C=np.fft.ifft(np.fft.fft(np.conj(ha),nfft)*np.conj(np.fft.fft(hb,nfft)))
got=np.array([C[m % nfft] for m in range(-(M-1),M)])
print('corr convention err:', np.max(np.abs(got-np.array(direct))))

sys.path.insert(0, os.path.abspath('r/a'))
import opt as OPT
o = OPT.Opt(N=194, alpha=0.06, beta=0.125, T=10.0, dt=0.02, delta=0.42, Pdeg=30)
ev, evec, tops = o.solve(ntop=2)
psi=o.psi_of(tops[0][1]); xi=o.xi; wi=o.wxi
E=np.exp(2*o.alpha*xi)+np.exp(2*o.beta*xi); nrm=float(np.sum(wi*E*np.abs(psi)**2))
print('opt lambda(Pdeg30,T=10,dt.02) =', tops[0][0], ' norm=',nrm)
fsym=lambda rho,lags: K.ksymbol(rho,lags,194)
for T,dt in [(10,0.02),(14,0.018),(18,0.014),(10,0.01),(10,0.005),(18,0.007)]:
    t0=time.time()
    Q=Qquad(194,0.06,0.125,T,dt,xi,wi,psi,fsym)
    print(f'T={T:.0f} dt={dt:.4f} M={int(round(2*T/dt))+1:5d}: <K>={Q.real:+.6e} lam={Q.real/nrm:+.6e} [{time.time()-t0:.2f}s]', flush=True)
