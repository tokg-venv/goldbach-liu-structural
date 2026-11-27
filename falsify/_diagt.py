
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea')); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'falsify'))
import numpy as np
import riesz

N=194; alpha=0.10; beta=0.125
Q = riesz.Q_N(N, alpha, beta, "sin4")
print("routea Q_N(sin4) =", Q)
for T,dt in [(20,0.05),(100,0.02),(500,0.01)]:
    t = -T + dt*np.arange(int(round(2*T/dt))+1)
    V = riesz.v_eval(np.concatenate([alpha+1j*t, beta+1j*t]), N, alpha, beta, "sin4")
    print(f"  T={T} dt={dt}: grid norm^2 = {dt*np.sum(np.abs(V)**2):.8f}  ratio to Q_N = {dt*np.sum(np.abs(V)**2)/Q:.6f}")
# direct check of isometry for sin4: (1/2pi) Int |V(u)|^2 / w_H dtau with u=e^{-tau}/N
a,b = riesz._support(N)
x,wq = np.polynomial.legendre.leggauss(4000)
tau = 0.5*(b-a)*x+0.5*(a+b); wt=0.5*(b-a)*wq
u = np.exp(-tau)/N
wH = np.exp(2*alpha*tau)+np.exp(2*beta*tau)
V = riesz.Vfun(u,"sin4")
print("  (1/2pi) Int |V|^2/wH dtau =", np.sum(wt*V**2/wH)/(2*np.pi))
print("  use v(s) at t=0:", riesz.v_eval(np.array([alpha+0j]),N,alpha,beta,"sin4"))
