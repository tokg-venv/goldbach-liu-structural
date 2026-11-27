
import sys, os, math, time
import numpy as np
sys.path.insert(0, os.path.abspath('r/a'))
import lib_k as K
import ll_core as LC

N, alpha, beta = 194, 0.06, 0.125
Ximax = math.log(N/2.0); L = math.log(math.pi/N)
q,wq = np.polynomial.legendre.leggauss(240)
xi = Ximax*q; wi = wq*Ximax
E = np.exp(2*alpha*xi)+np.exp(2*beta*xi)

def flat_top(x, r0=0.4):
    x=np.asarray(x,float); out=np.zeros_like(x); m=np.abs(x)<=r0; out[m]=1.0
    m2=(np.abs(x)>r0)&(np.abs(x)<1.0); t=(np.abs(x[m2])-r0)/(1.0-r0)
    out[m2]=np.exp(-1.0/(1.0-t**2)); return out

def cheb(nodes,deg):
    x=np.asarray(nodes,float); T=np.empty((deg+1,len(x))); T[0]=1.0
    if deg>=1: T[1]=x
    for a in range(2,deg+1): T[a]=2*x*T[a-1]-T[a-2]
    return T

T=100.0; dt=0.05
M=int(round(2*T/dt))+1
ts=-T+dt*np.arange(M); lags=np.arange(-(M-1),M)*dt
print('M=',M,'building symbols...', flush=True); t0=time.time()
Sf={round(r,12): K.ksymbol(r,lags,N) for r in (2*alpha,alpha+beta,2*beta)}
SN=LC.S_ser(N); St={round(r,12): SN*np.exp((r+1j*lags)*L) for r in (2*alpha,alpha+beta,2*beta)}
print('symbols in %.1fs'%(time.time()-t0), flush=True)
Eph=np.exp(1j*np.outer(ts,xi))
nfft=2*M

def Qvals(psi):
    """returns (Q_full, Q_triv)"""
    hs=[(Eph*(wi*psi*np.exp((alpha,beta)[c]*xi))[None,:]).sum(axis=1)/math.sqrt(2*math.pi) for c in (0,1)]
    D=[K.X1(s+1j*ts)/(1.0+s+1j*ts) for s in (alpha,beta)]
    Lo=[np.conj(hs[c])*D[c] for c in (0,1)]
    Ro=[hs[c]*np.conj(D[c]) for c in (0,1)]
    FL=[np.fft.fft(Lo[c],nfft) for c in (0,1)]
    FR=[np.fft.fft(np.conj(Ro[c]),nfft) for c in (0,1)]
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
    return out

rng=np.random.default_rng(42)
Cheb=cheb(q,6)
rows=[]
# candidates: random flat-top x cheb combos, plus bumps at several centres/widths
cands=[]
for k in range(8):
    coef=rng.normal(size=7)
    p=flat_top(q,0.4)*(Cheb.T@coef)
    cands.append(('rand%d'%k,p))
for c0 in (-4.2,-3.8,-3.0):
    for d in (0.25,0.5):
        cands.append(('bump %.2f/%.2f'%(c0,d), flat_top((xi-c0)/d)/flat_top(np.array([0.0]),0.4)[0]))
for name,psi in cands:
    psi=np.asarray(psi,complex)
    nrm=float(np.sum(wi*E*np.abs(psi)**2))
    if nrm<1e-12: continue
    psi=psi/math.sqrt(nrm)
    Qf,Qt=Qvals(psi)
    rows.append((name,Qf.real,Qt.real,Qf.real-Qt.real))
    print('%-16s Q_full=%+.4e  Q_triv=%+.4e  Q_W=%+.4e'%(name,Qf.real,Qt.real,Qf.real-Qt.real), flush=True)
arr=np.array([[r[1],r[3]] for r in rows])
print('max |Q_full| over %d bandlimited psi: %.3e'%(len(rows),np.max(np.abs(arr[:,0]))))
print('max |Q_triv|: %.3e'%np.max(np.abs(arr[:,1])))
