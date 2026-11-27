
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.abspath('r/a'))
import lib_k as K
import ll_core as LC

def prep(N, alpha, beta, T, dt, xi, wi, psi):
    M = int(round(2*T/dt)) + 1
    ts = -T + dt*np.arange(M)
    E = np.exp(1j*np.outer(ts, xi))
    hs = [(E*(wi*psi*np.exp((alpha,beta)[c]*xi))[None,:]).sum(axis=1)/math.sqrt(2*math.pi) for c in (0,1)]
    D = [K.X1(s+1j*ts)/(1.0+s+1j*ts) for s in (alpha,beta)]
    L = [np.conj(hs[c])*D[c] for c in (0,1)]
    R = [hs[c]*np.conj(D[c]) for c in (0,1)]
    lags = np.arange(-(M-1), M)*dt
    nfft = 2*M
    FL = [np.fft.fft(L[c], nfft) for c in (0,1)]
    FR = [np.fft.fft(np.conj(R[c]), nfft) for c in (0,1)]
    return dict(N=N,alpha=alpha,beta=beta,T=T,dt=dt,ts=ts,lags=lags,nfft=nfft,FL=FL,FR=FR,hs=hs,M=M)

def Qsym(P, syms):
    Q=0.0+0j
    for a_ in (0,1):
        for b_ in (0,1):
            rho=round((P['alpha'],P['beta'])[a_]+(P['alpha'],P['beta'])[b_],12)
            C=np.fft.ifft(P['FL'][a_]*np.conj(P['FR'][b_]))
            corr=np.array([C[m % P['nfft']] for m in range(-(P['M']-1),P['M'])])
            Q+=P['dt']**2*np.sum(syms[rho]*corr)
    return Q

def syms_full(N, lags):
    return {round(r,12): K.ksymbol(r,lags,N) for r in (0.12,0.185,0.25)}

def syms_triv(N, lags):
    SN=LC.S_ser(N); L=math.log(math.pi/float(N))
    out={}
    for r in (0.12,0.185,0.25):
        out[round(r,12)]=SN*np.exp((r+1j*lags)*L)
    return out

sys.path.insert(0, os.path.abspath('r/a'))
import opt as OPT
o = OPT.Opt(N=194, alpha=0.06, beta=0.125, T=10.0, dt=0.02, delta=0.42, Pdeg=30)
ev,evec,tops=o.solve(ntop=2)
psi=o.psi_of(tops[0][1]); xi=o.xi; wi=o.wxi
E=np.exp(2*o.alpha*xi)+np.exp(2*o.beta*xi); nrm=float(np.sum(wi*E*np.abs(psi)**2))
print('opt lam=',tops[0][0],'nrm=',nrm)
print('T     dt     Q_full          Q_triv         Q_W=Qf-Qt      lam_full    lam_W')
for T,dt in [(10,0.02),(14,0.018),(18,0.014),(18,0.01),(25,0.02),(40,0.02),(60,0.02),(100,0.02),(200,0.02)]:
    t0=time.time()
    P=prep(194,0.06,0.125,T,dt,xi,wi,psi)
    Qf=Qsym(P, syms_full(194,P['lags']))
    Qt=Qsym(P, syms_triv(194,P['lags']))
    print(f'{T:4.0f} {dt:.4f} {Qf.real:+.6e} {Qt.real:+.6e} {Qf.real-Qt.real:+.6e} {Qf.real/nrm:+.5e} {(Qf.real-Qt.real)/nrm:+.5e}  [{time.time()-t0:.1f}s]', flush=True)
