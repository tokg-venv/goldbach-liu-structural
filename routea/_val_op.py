import sys, os, time, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import ll_core as L, fastzeta as FZ, toperator as O
from riesz import v_eval
from scipy.special import gamma as Gamma

N=194; alpha=0.06; beta=0.125; kind="sin4"
p=97; CHI,js=L.char_table(p); phiN=float(p-1); SN=L.S_ser(N)
T=4.0; Nt=101
t,dt = O.make_grid(T,Nt)
vs = {x: v_eval(x+1j*t,N,alpha,beta,kind) for x in (alpha,beta)}
Gm = {x: O.g_matrix(t,x,p,CHI) for x in (alpha,beta)}
mm=np.arange(-(Nt-1),Nt)

for (x,y) in [(alpha,alpha),(alpha,beta),(beta,beta)]:
    s=x+1j*t; zbar=y-1j*t
    Vs=np.conj(vs[x])/(1+s); wz=vs[y]/(1+zbar)
    c=x+y; w=c+1j*mm*dt
    # D: direct double sum
    Dv=FZ.D_arr(w,N)
    idx = np.arange(2*Nt-1)
    Dmat = Dv[(np.arange(Nt)[:,None]-np.arange(Nt)[None,:]+(Nt-1))]
    direct = -dt*dt*np.real(np.sum(Dmat*np.outer(Vs,wz)))
    hank = -dt*dt*np.real(np.sum(Dv*O._xcorr(Vs,wz)))
    print(f"D  x={x:.3f} y={y:.3f}: direct={direct:.12e} hankel={hank:.12e} diff={abs(direct-hank):.2e}")
    # K: direct
    Aw=O.A_of_w(w,SN,N); Gw=Gamma(w); Giw=Gamma(1-w)
    G05ms=Gamma(0.5-s); G05ps=Gamma(0.5+s); G05pz=Gamma(0.5+zbar); G05mz=Gamma(0.5-zbar)
    Kmat = (Aw*Gw)[np.arange(Nt)[:,None]-np.arange(Nt)[None,:]+(Nt-1)]*(
            G05ms[:,None]/G05pz[None,:] + G05mz[None,:]/G05ps[:,None] - G05ms[:,None]*G05mz[None,:]/Giw[np.arange(Nt)[:,None]-np.arange(Nt)[None,:]+(Nt-1)])
    kdirect = -dt*dt*np.real(np.sum(Kmat*np.outer(Vs,wz)))
    kk = O.quad_form(N=N,alpha=alpha,beta=beta,kind=kind,T=T,Nt=Nt,parts=("K",),verbose=False)
    print(f"K  x={x:.3f} y={y:.3f}: direct={kdirect:.12e}")
    # P: (2/phi) sum |b|^2
    b = dt*np.sum((Gm[y]/(1+zbar)[:,None])*vs[y][:,None],axis=0)
    print(f"P  pair: {(2.0/phiN)*float(np.sum(np.abs(b)**2)):.6e}")
