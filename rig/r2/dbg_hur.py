import sys, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'certify'), os.path.join(ROOT,'rig','r'), os.path.join(ROOT,'rig','r2')]:
    sys.path.insert(0,p)
import ll_core as lc
import run_conv as RC

s0=0.56; a=np.array([1.0/97])
N=64; K=20
tot=0.0
for n in range(N): tot += (a+n)**(-s0)
w=a+N
t1 = w**(1-s0)/(s0-1); t2 = 0.5*w**(-s0)
ser = 0.0
rs = np.ones_like(a)
for k in range(1,K+1):
    m=2*k-1
    rs = np.full_like(a, s0) if k==1 else rs*(s0+(m-2))*(s0+(m-1))
    ser += float(lc._B[2*k])/math.factorial(2*k)*rs*w**(-s0-2*k+1)
print('ll    sumpart=%.6e tail1=%.6e tail2=%.6e ser=%.6e total=%.6e'
      %(float(np.ravel(tot.real)[0]),float(t1[0].real),float(t2[0].real),float(ser[0].real),float(lc.hurwitz(s0,a)[0].real)))
Zf, Zdf, Nn = RC.hurwitz_and_deriv(np.array([0.56]), a, Nn=64, K=20)
print('fast total=%.6e'%float(Zf[0,0].real))
print('diff=%.3e'%(Zf[0,0]-lc.hurwitz(s0,a)[0]))
