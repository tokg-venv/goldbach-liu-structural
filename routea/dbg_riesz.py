import numpy as np, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from riesz import *
from riesz import _support
import ll_core as L
N=194; alpha=0.06; beta=0.125; sigma=0.08; kind="sin4"
a,b=_support(N); tau0=0.5*(a+b); scl=0.25*(b-a)
psi_t=lambda tau: np.exp(-((tau-tau0)/scl)**2)
# (1) check tildeV(s) = (1+s)tildePhi(s)
ss = np.array([0.08+3.3j, 0.08-1.7j, 2.0+0.5j])
tp = tildePhi(ss, kind)
# tildeV directly
x,wq=np.polynomial.legendre.leggauss(400)
vv=0.5*(math.log(2/3)-math.log(1/3))*x+0.5*(math.log(2/3)+math.log(1/3))
Vg = Vfun(np.exp(vv), kind)
tV = np.exp(ss[:,None]*vv[None,:]) @ (0.5*(math.log(2/3)-math.log(1/3))*wq*Vg)
print("tildeV vs (1+s)tildePhi:", np.abs(tV-(1+ss)*tp)/np.abs(tV))
# (2) Mellin inversion: Phi(u) = (1/2pi i)int tildePhi(s) u^{-s} ds  for u in support
u0=0.5
Tt=80.0; dt=0.01; ts=np.arange(-Tt,Tt+1e-9,dt)
s=0.5+1j*ts
val=(1/(2*math.pi))*np.trapezoid(tildePhi(s,kind)*u0**(-s),ts)
print("Mellin inversion at u=0.5: got",val,"exact",Phi(np.array([u0]),kind)[0])
val2=(1/(2*math.pi))*np.trapezoid(tV_t:=None if False else (1+s)*tildePhi(s,kind)*u0**(-s),ts)
print("Mellin inversion of V: got",val2,"exact V(0.5)=",Vfun(np.array([u0]),kind)[0])
# (3) ell_N(h) three ways
taus=np.linspace(tau0-6*scl,tau0+6*scl,2000); wt=np.gradient(taus); pt=psi_t(taus)
def hfun(s):
    return (np.exp(np.atleast_1d(s)[:,None]*taus[None,:]) @ (pt*wt))/math.sqrt(2*math.pi)
for T,ndt in [(60,4801),(80,6401),(40,3201)]:
    ts2=np.linspace(-T,T,ndt); s2=sigma+1j*ts2
    h=hfun(s2)
    integ=N**s2*tildePhi(s2,kind)*(1+s2)*h
    lhs=float(np.real(np.trapezoid(integ,ts2)/(2*math.pi)))
    print(f"  contour: T={T} nt={ndt}: ell_N(h)={lhs:.10e}")
# formula with V
a2=np.linspace(a-3,b+3,4000); wq2=np.gradient(a2)
form=float(np.sum(psi_t(a2)*Vfun(np.exp(-a2)/N,kind)*wq2)/math.sqrt(2*math.pi))
print("  formula (1/sqrt2pi) Int psi V(e^-tau/N) dtau =",form)
rhs=float(np.sum(psi_t(a2)*psi_v(a2,N,alpha,beta,kind)*(np.exp(2*alpha*a2)+np.exp(2*beta*a2))*wq2))
print("  <h,v> =",rhs)
