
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
# 用 ab 重建 s_e: 对内部元素 e=1..len-2, s_e = -Mg[1][e-1]
u=np.asarray(un,dtype=np.float64); dd=np.asarray(d,dtype=np.float64)
ne=len(u)-1
s_from_ab = -Mg[1][0:ne-2]   # e=1..ne-1 -> index e-1=0..ne-2
# 对应 Δd: (dd[e+1]-dd[e]) for e=1..ne-1 -> dd[2:]-dd[1:-1]
delt = dd[2:]-dd[1:-1]
print('len s',len(s_from_ab),'len delt',len(delt))
tot2=float(np.sum(s_from_ab*delt*delt))
print('quad via s_from_ab =', repr(tot2), ' h7=', repr(q1))
# 直接算 s_e
xg,wg=np.polynomial.legendre.leggauss(8)
tot=0.0
for e in range(ne):
    a=u[e]; h=u[e+1]-a; t=(xg+1)/2
    uu=a+h*t; wt=h*wg/2
    s=np.sum(wt*W_fun(uu,N,al_f,be))/(2*math.pi*h*h)
    tot += s*(dd[e+1]-dd[e])**2
print('direct full sum=',repr(tot))
# 差异集中在哪
sd = s_from_ab - np.array([ (lambda e: np.sum(( (xg+1)/2 * (u[e+1]-u[e]) )*0+1))(e) for e in range(ne-1)])
# 逐元素比较 s
mx=0; arg=None
for e in range(1,ne):
    a=u[e]; h=u[e+1]-a; t=(xg+1)/2
    uu=a+h*t; wt=h*wg/2
    s=np.sum(wt*W_fun(uu,N,al_f,be))/(2*math.pi*h*h)
    s_ab = -Mg[1][e-1]
    rel=abs(s-s_ab)/abs(s)
    if rel>mx: mx=rel; arg=(e,a,h,s,s_ab)
print('max rel s diff', mx, arg)
