import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import psi_v, _support
N=194; a=0.06; b=0.125; t1,t2=_support(N)
x,wq = np.polynomial.legendre.leggauss(400)
tau = 0.5*(t2-t1)*x + 0.5*(t1+t2)
def vtest(p, T):
    coef = 0.5*(t2-t1)*wq*p*np.exp(a*tau)/np.sqrt(2*np.pi)
    return abs(np.sum(coef*np.exp(1j*T*tau)))
# known smooth test function (C-infinity flat)
utf = 0.5*(t1+t2); sc=0.5*(t2-t1)
psm = np.exp(-1.0/(1-((tau-utf)/sc)**2))
print("smooth test fn FT:", [f"{vtest(psm,T):.3e}" for T in (10,20,40,80)])
# psi for sin4
p4 = psi_v(tau,N,a,b,"sin4")
print("psi_sin4 FT      :", [f"{vtest(p4,T):.3e}" for T in (10,20,40,80)])
# compare psi_sin4 with its own smooth interpolation? look for high-freq content:
print("psi_sin4 at 8 uniform:", np.array2string(psi_v(np.linspace(t1,t2,8),N,a,b,"sin4"),precision=5))
# very fine profile near left edge
tt=np.linspace(t1,t1+0.06,13)
print("near left edge:", np.array2string(psi_v(tt,N,a,b,"sin4"),precision=6))
tt2=np.linspace(t2-0.06,t2,13)
print("near right edge:", np.array2string(psi_v(tt2,N,a,b,"sin4"),precision=6))
