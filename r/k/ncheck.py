
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.abspath('r/a'))
import lib_k as K
import ll_core as LC
def flat_top(x, r0=0.4):
    x=np.asarray(x,float); out=np.zeros_like(x); m=np.abs(x)<=r0; out[m]=1.0
    m2=(np.abs(x)>r0)&(np.abs(x)<1.0); t=(np.abs(x[m2])-r0)/(1.0-r0)
    out[m2]=np.exp(-1.0/(1.0-t**2)); return out
T=100.0; dt=0.05
M=int(round(2*T/dt))+1; ts=-T+dt*np.arange(M); lags=np.arange(-(M-1),M)*dt
nfft=2*M
for N in (262,382):
    alpha,beta=0.06,0.125
    Ximax=math.log(N/2.0); L=math.log(math.pi/N)
    q,wq=np.polynomial.legendre.leggauss(240); xi=Ximax*q; wi=wq*Ximax
    E=np.exp(2*alpha*xi)+np.exp(2*beta*xi); Eph=np.exp(1j*np.outer(ts,xi))
    t0=time.time()
    Sf={round(r,12): K.ksymbol(r,lags,N) for r in (2*alpha,alpha+beta,2*beta)}
    SN=LC.S_ser(N); St={round(r,12): SN*np.exp((r+1j*lags)*L) for r in (2*alpha,alpha+beta,2*beta)}
    print(f'N={N} band Xi={Ximax:.4f} L={L:.4f} symbols {time.time()-t0:.0f}s', flush=True)
    cands={'bump@L/0.25':flat_top((xi-L)/0.25),'bump@-3.0/0.5':flat_top((xi+3.0)/0.5),'wide':flat_top(q,0.4).astype(complex)}
    for name,psi in cands.items():
        psi=np.asarray(psi,complex); nrm=float(np.sum(wi*E*np.abs(psi)**2)); psi/=math.sqrt(nrm)
        hs=[(Eph*(wi*psi*np.exp((alpha,beta)[c]*xi))[None,:]).sum(axis=1)/math.sqrt(2*math.pi) for c in (0,1)]
        D=[K.X1(s+1j*ts)/(1.0+s+1j*ts) for s in (alpha,beta)]
        Lo=[np.conj(hs[c])*D[c] for c in (0,1)]; Ro=[hs[c]*np.conj(D[c]) for c in (0,1)]
        FL=[np.fft.fft(Lo[c],nfft) for c in (0,1)]; FR=[np.fft.fft(np.conj(Ro[c]),nfft) for c in (0,1)]
        out=[]
        for syms in (Sf,St):
            Q=0.0+0j
            for a_ in (0,1):
                for b_ in (0,1):
                    rho=round((alpha,beta)[a_]+(alpha,beta)[b_],12)
                    C=np.fft.ifft(FL[a_]*np.conj(FR[b_]))
                    corr=np.array([C[m % nfft] for m in range(-(M-1),M)])
                    Q+=dt*dt*np.sum(syms[rho]*corr)
            out.append(Q)
        print('   %-14s Q_full=%+.4e Q_triv=%+.4e Q_W=%+.4e'%(name,out[0].real,out[1].real,out[0].real-out[1].real), flush=True)
