
import numpy as np, math
def make_h(c0=-4.0, d=0.5, n=4001):
    q,wq=np.polynomial.legendre.leggauss(n); xi=c0+d*q; w=wq*d
    psi=np.exp(-1.0/np.maximum(1e-12,1-q**2)); return xi,w,psi
xi,w,psi=make_h(); c=0.06
def conjh_line(t):
    return (np.exp(1j*np.outer(t,xi))@(w*psi*np.exp(c*xi))).conj()/math.sqrt(2*math.pi)
def lhs(A,T=400.0,dt=0.01):
    t=np.arange(int(T/dt)+1)*dt; ts=np.concatenate([-t[:0:-1],t])
    integ=conjh_line(ts)*np.exp(-(c+1j*ts)*math.log(A))/(1.0+c+1j*ts)*1j
    return np.trapezoid(integ,ts)
def rhs(A):
    lo=-math.log(A); m=xi<lo
    return 1j*math.sqrt(2*math.pi)*A*np.sum(w[m]*np.conj(psi[m])*np.exp((1+2*c)*xi[m]))
print('A      LHS                  RHS                  |rel.err|')
for A in [0.2,0.5,1.0,2.0,5.0,20.0,60.0,120.0]:
    L=lhs(A); R=rhs(A); d=abs(L-R)/max(1e-30,abs(R))
    print(f'{A:7.2f} {L:+.8e} {R:+.8e} {d:.2e}')
