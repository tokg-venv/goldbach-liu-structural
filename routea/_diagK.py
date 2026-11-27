import sys, os, numpy as np, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import importlib
import toperator as O
import ll_core as L
from riesz import v_eval
from scipy.special import gamma as Gamma, loggamma
N=194; alpha=0.06; beta=0.125; kind="sin4"; SN=L.S_ser(N)
# (1) PN_vec accuracy on the K grid (c=0.12, Im up to 40) vs high-accuracy recompute
c=0.12; taus=np.array([0.,5.,10.,20.,30.,40.])
w=c+1j*taus
pn1=O.PN_vec(w,N)
# high accuracy: Euler product primes to 1e6 + careful tail with many nodes
PR=L.primes_upto(10**6); PR=PR[PR>2]; LP=np.log(PR.astype(float))
def pn_acc(w, npts=200000):
    w=np.atleast_1d(np.asarray(w,np.complex128)); tot=np.zeros_like(w)
    for p in PR:
        if N%p: tot += np.log1p(p**(-w)/(p-2))
    X=float(PR[-1]); cc=np.asarray(w).real
    for i in range(len(w)):
        V=60/max(cc[i],1e-6); vv=np.linspace(0,V,npts)
        f=np.exp(-w[i]*vv)/(np.log(X)+vv)
        tot[i]+= X**(-w[i])*np.trapezoid(f,vv)
        f2=np.exp(-2*w[i]*vv)/(np.log(X)+vv)
        tot[i]-= 0.5*X**(-2*w[i])*np.trapezoid(f2,vv)
    return np.exp(tot)
pn2=pn_acc(w, npts=100000)
print("PN_vec vs accurate:")
for i in range(len(w)): print(f"  Im={taus[i]:5.1f}  PN_vec={pn1[i]:.6e}  acc={pn2[i]:.6e}  rel={abs(pn1[i]-pn2[i])/abs(pn2[i]):.2e}")
# (2) magnitudes of the pieces of the K part at T=14,20
for T in (10.,14.,20.):
    Nt=int(round(2*T/0.02))+1; t,dt=O.make_grid(T,Nt); mm=np.arange(-(Nt-1),Nt); mdt=mm*dt
    vs={x: v_eval(x+1j*t,N,alpha,beta,kind) for x in (alpha,beta)}
    maxes={}
    for x in (alpha,beta):
        s=x+1j*t; Vs=np.conj(vs[x])/(1+s)
        Gms=loggamma(0.5-s); Gps=loggamma(0.5+s)
        for y in (alpha,beta):
            zbar=y-1j*t; wz=vs[y]/(1+zbar)
            Gpz=loggamma(0.5+zbar); Gmz=loggamma(0.5-zbar)
            c2=x+y; w=c2+1j*mdt
            lw=loggamma(w); liw=loggamma(1-w)
            Aw=O.A_of_w(w,SN,N)
            u1=np.exp(Gms)*Vs; v1=wz*np.exp(-Gpz)
            u2=Vs*np.exp(-Gps); v2=np.exp(Gmz)*wz
            u3=np.exp(Gms)*Vs; v3=np.exp(Gmz)*wz
            cc1=O._xcorr(u1,v1); cc2=O._xcorr(u2,v2); cc3=O._xcorr(u3,v3)
            h1=np.exp(np.log(Aw)+lw); h3=np.exp(np.log(Aw)-liw)
            print(f" T={T:5.1f} ({x:.2f},{y:.2f}): max|h1|={np.max(np.abs(h1)):.3e} max|Aw/Giw|={np.max(np.abs(h3)):.3e} max|cc1|={np.max(np.abs(cc1)):.3e} max|cc2|={np.max(np.abs(cc2)):.3e} max|cc3|={np.max(np.abs(cc3)):.3e}  K1={np.sum(h1*cc1):.3e} K3={-np.sum(h3*cc3):.3e}")
