import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import psi_v, _support
import numpy as np
N=194; a=0.06; b=0.125
t1,t2=_support(N); L=t2-t1
kind="bump"
# high-res samples of psi
M=20001
tau=np.linspace(t1,t2,M); h=tau[1]-tau[0]
p=psi_v(tau,N,a,b,kind)
print("psi range:",p.min(),p.max(), " endpoints:",p[0],p[-1],p[1],p[-2])
# finite differences near endpoints
print("d1 near left:", (p[1]-p[0])/h, (p[2]-p[1])/h, (p[3]-p[2])/h)
print("d1 near right:", (p[-1]-p[-2])/h, (p[-2]-p[-3])/h)
print("d2 near left:", (p[2]-2*p[1]+p[0])/h**2, (p[3]-2*p[2]+p[1])/h**2)
print("d2 near right:", (p[-1]-2*p[-2]+p[-3])/h**2)
print("d3 near left:", (p[3]-3*p[2]+3*p[1]-p[0])/h**3)
# FFT of psi*e^{x tau}
x=a
g = p*np.exp(x*tau)
G = np.fft.rfft(g)*h/np.sqrt(2*np.pi)
freq = 2*np.pi*np.fft.rfftfreq(M,h)
# v(x+it) = 1/sqrt2pi Int psi e^{x tau} e^{i t tau} dtau = G at freq t
for T in (5,10,20,30):
    i=np.argmin(np.abs(freq-T)); print(f"FFT |v| at t={T}: {abs(G[i]):.6e}  (freq {freq[i]:.4f})")
print("psi smoothness: max|d4 psi| approx:", np.max(np.abs(np.diff(p,4)))/h**4)
