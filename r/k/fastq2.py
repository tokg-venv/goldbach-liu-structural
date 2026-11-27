
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.abspath('r/a'))
import lib_k as K

def Qquad(N, alpha, beta, T, dt, xi, wi, psi, symfun):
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
    FR = [np.fft.fft(np.conj(R[c]), nfft) for c in (0,1)]
    Q = 0.0+0j
    for a_ in (0,1):
        for b_ in (0,1):
            rho = round((alpha,beta)[a_]+(alpha,beta)[b_],12)
            C = np.fft.ifft(FL[a_]*np.conj(FR[b_]))
            corr = np.array([C[m % nfft] for m in range(-(M-1), M)])
            Q += dt*dt*np.sum(syms[rho]*corr)
    return Q

sys.path.insert(0, os.path.abspath('r/a'))
import opt as OPT
o = OPT.Opt(N=194, alpha=0.06, beta=0.125, T=10.0, dt=0.02, delta=0.42, Pdeg=30)
ev, evec, tops = o.solve(ntop=2)
psi=o.psi_of(tops[0][1]); xi=o.xi; wi=o.wxi
E=np.exp(2*o.alpha*xi)+np.exp(2*o.beta*xi); nrm=float(np.sum(wi*E*np.abs(psi)**2))
# reference: use Opt's own Mt
Mt = o._Mgrid()
Qref = np.sum((wi*np.conj(psi))[:,None]*Mt*(wi*psi)[None,:])
Qref2 = Qref.real  # true quadratic form (non-symmetrized)
Qref_sym = np.sum((wi*np.conj(psi))[:,None]*0.5*(Mt+Mt.conj().T)*(wi*psi)[None,:]).real
print('Opt eigenvalue:', tops[0][0])
print('Q from Mt (raw)      =', Qref, ' lam=',Qref.real/nrm)
print('Q from Mt (sym)      =', Qref_sym, ' lam=',Qref_sym/nrm)
fsym=lambda rho,lags: K.ksymbol(rho,lags,194)
for T,dt in [(10,0.02),(14,0.018),(18,0.014)]:
    Q=Qquad(194,0.06,0.125,T,dt,xi,wi,psi,fsym)
    print(f'Qquad T={T} dt={dt}: Q={Q.real:+.6e} lam={Q.real/nrm:+.6e}  (imag={Q.imag:+.2e})', flush=True)
