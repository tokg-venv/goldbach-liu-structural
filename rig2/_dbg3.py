
import sys, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
print('len nodes',len(nodes),'len c',len(c),'len un',len(un),'len d',len(d))
al_f=1.0/math.log(N); dl_f=0.125-al_f
p=2*al_f; q=2*dl_f
def kap(m): return m**p/(1.0+m**(-q))
# direct fine quadrature of Int kap(m)(f/2 - m f')^2 dm over elements
tot=0.0
xg,wg=np.polynomial.legendre.leggauss(16)
for e in range(len(nodes)-1):
    a=nodes[e]; b=nodes[e+1]; h=b-a
    La=c[e]; Lb=c[e+1]; s=(Lb-La)/h
    m=a+h*(xg+1)/2; wt=h*wg/2
    L=(La+s*(m-a))/2 - m*s
    tot += np.sum(wt*kap(m)*L*L)
print('direct integral =',tot, '  norm2 =', tot/(2*math.pi*N))
# h7 Mb comparison using own band
exec(open('h7/lib2.py').read())
Mb,_=build_Mb(nodes,N,al_f,0.125)
cint=c[1:-1]
print('c^T Mb c =', float(cint@band_mv(Mb,cint)))
# 逐元素比较 h7 m00/m11/m01 vs 直接
for e in [0,1,2,5,10,100,800]:
    a=nodes[e]; b=nodes[e+1]; h=b-a
    m=a+h*(xg+1)/2; wt=h*wg/2
    kapv=kap(m)
    v0=(1-(xg+1)/2)/2 + m/h; v1=(xg+1)/2/2 - m/h
    m00=np.sum(wt*kapv*v0*v0)/(2*math.pi*N); m11=np.sum(wt*kapv*v1*v1)/(2*math.pi*N); m01=np.sum(wt*kapv*v0*v1)/(2*math.pi*N)
    La=c[e]; Lb=c[e+1]; s=(Lb-La)/h
    L=(La+s*(m-a))/2 - m*s
    direct=np.sum(wt*kapv*L*L)/(2*math.pi*N)
    quad=La*La*m00+2*La*Lb*m01+Lb*Lb*m11
    print('e=%4d a=%.4g h=%.4g direct=%.6e quad=%.6e La=%.4g Lb=%.4g'%(e,a,h,direct,quad,La,Lb))
