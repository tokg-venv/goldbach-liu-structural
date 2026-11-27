
import sys, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); un=z['un']; d=z['d']
al_f = 1.0/math.log(N); be=0.125
exec(open('h7/lib2.py').read())
Mg,_=build_Mg(un,N,al_f,be)
dint=d[1:-1]
q1=float(dint@band_mv(Mg,dint))
# 直接按 build_Mg 的定义求和
u=np.asarray(un,dtype=np.float64); dd=np.asarray(d,dtype=np.float64)
xg,wg=np.polynomial.legendre.leggauss(8)
tot=0.0
for e in range(len(u)-1):
    a=u[e]; h=u[e+1]-a; t=(xg+1)/2
    uu=a+h*t; wt=h*wg/2
    s=np.sum(wt*W_fun(uu,N,al_f,be))/(2*math.pi*h*h)
    tot += s*(dd[e+1]-dd[e])**2
print('direct s_e sum =', repr(tot), ' h7 quad=', repr(q1), ' rel', (tot-q1)/q1)
# 检查 ab 与 s
nd=len(u)-2
print('shape Mg', Mg.shape, nd)
# 手算 quadratic form via ab
x=dint
y=Mg[0]*x; y[:-1]+=Mg[1][:-1]*x[1:]; y[1:]+=Mg[1][:-1]*x[:-1]
print('manual band quad =', repr(float(x@y)))
