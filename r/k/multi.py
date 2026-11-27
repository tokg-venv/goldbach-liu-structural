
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
    L_ = [np.conj(hs[c])*D[c] for c in (0,1)]
    R_ = [hs[c]*np.conj(D[c]) for c in (0,1)]
    lags = np.arange(-(M-1), M)*dt
    nfft = 2*M
    FL = [np.fft.fft(L_[c], nfft) for c in (0,1)]
    FR = [np.fft.fft(np.conj(R_[c]), nfft) for c in (0,1)]
    return dict(N=N,alpha=alpha,beta=beta,T=T,dt=dt,ts=ts,lags=lags,nfft=nfft,FL=FL,FR=FR,M=M)

def Qsym(P, syms):
    Q=0.0+0j
    for a_ in (0,1):
        for b_ in (0,1):
            rho=round((P['alpha'],P['beta'])[a_]+(P['alpha'],P['beta'])[b_],12)
            C=np.fft.ifft(P['FL'][a_]*np.conj(P['FR'][b_]))
            corr=np.array([C[m % P['nfft']] for m in range(-(P['M']-1),P['M'])])
            Q+=P['dt']**2*np.sum(syms[rho]*corr)
    return Q

def flat_top(x, r0=0.4):
    x = np.asarray(x, dtype=float); out = np.zeros_like(x)
    m = np.abs(x)<=r0; out[m]=1.0
    m2=(np.abs(x)>r0)&(np.abs(x)<1.0); t=(np.abs(x[m2])-r0)/(1.0-r0)
    out[m2]=np.exp(-1.0/(1.0-t**2)); return out

N, alpha, beta = 194, 0.06, 0.125
Ximax = math.log(N/2.0)
q,wq = np.polynomial.legendre.leggauss(240)
xi = Ximax*q; wi = wq*Ximax
E = np.exp(2*alpha*xi)+np.exp(2*beta*xi)

# candidate psi families supported inside the band
def make(name):
    if name=='flat_opt':   # r/a smooth optimum
        sys.path.insert(0, os.path.abspath('r/a')); import opt as OPT
        o=OPT.Opt(N=N,alpha=alpha,beta=beta,T=10.0,dt=0.02,delta=0.42,Pdeg=30)
        ev,evec,tops=o.solve(ntop=1); psi=o.psi_of(tops[0][1])
        # interpolate to our xi grid (o.xi equals our xi? o.center=L, delta .42 => different)
        # just use o's own grid
        return o.xi, o.wxi, psi
    if name=='bump_wide':  # smooth flat-top covering full band
        return xi, wi, flat_top(q,0.4).astype(complex)
    if name=='bump_narrow':
        return xi, wi, (np.exp(-((xi+3.84)/0.30)**2)).astype(complex)
    if name=='gauss_band':
        return xi, wi, (np.exp(-((xi+3.84)/0.60)**2)+0.35*np.exp(-((xi+2.6)/0.5)**2)).astype(complex)
    raise KeyError(name)

for name in ['flat_opt','bump_wide','bump_narrow','gauss_band']:
    xx,ww,psi = make(name)
    nrm = float(np.sum(ww*(np.exp(2*alpha*xx)+np.exp(2*beta*xx))*np.abs(psi)**2))
    psi = psi/math.sqrt(nrm)
    print('===', name, 'norm==1', flush=True)
    for T in (25.0, 40.0):
        P = prep(N,alpha,beta,T,0.02,xx,ww,psi)
        Sf = {round(r,12): K.ksymbol(r,P['lags'],N) for r in (2*alpha,alpha+beta,2*beta)}
        Qt = np.zeros(1,complex)
        SN=LC.S_ser(N); L=math.log(math.pi/N)
        St = {round(r,12): SN*np.exp((r+1j*P['lags'])*L) for r in (2*alpha,alpha+beta,2*beta)}
        Qf=Qsym(P,Sf); Qtv=Qsym(P,St)
        print(f'  T={T:4.0f}: Q_full={Qf.real:+.6e} Q_triv={Qtv.real:+.6e} Q_W={Qf.real-Qtv.real:+.6e}', flush=True)
