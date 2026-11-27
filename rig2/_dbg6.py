
import sys, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); un=z['un']; d=z['d']
al_f = 1.0/math.log(N); be=0.125; dl_f=be-al_f
print('al_f',repr(al_f))
# h7 Mg
exec(open('h7/lib2.py').read())
Mg,_=build_Mg(un,N,al_f,be)
dint=d[1:-1]
q1=float(dint@band_mv(Mg,dint))
print('h7 Mg quad =', repr(q1))
# 我的 Simpson
u=np.asarray(un,dtype=np.float64); dd=np.asarray(d,dtype=np.float64)
h=np.diff(u); slope=np.diff(dd)/h
p=2*al_f; q=2*dl_f
def W(uu):
    t=N*uu; lt=np.log(t)
    return np.exp(p*lt)*(uu**3)/(1.0+np.exp(-q*lt))
a=u[:-1]; b=u[1:]; mid=0.5*(a+b)
val=(h/6.0)*(W(a)+4.0*W(mid)+W(b))
tot=np.sum(val*slope*slope)/(2*math.pi)
print('simpson quad =', repr(tot))
print('diff rel =', (tot-q1)/q1)
# 8 点 Gauss 逐单元 (与 h7 相同)
xg,wg=np.polynomial.legendre.leggauss(8)
tot8=0.0
for e in range(len(u)-1):
    a=e and u[e] or u[e]; bb=u[e+1]; hh=bb-a
    mm=a+hh*(xg+1)/2; wt=hh*wg/2
    tot8 += np.sum(wt*W(mm))*(slope[e]**2)
tot8/=2*math.pi
print('8pt gauss =', repr(tot8), 'diff vs h7', (tot8-q1)/q1)
# 检查单个粗单元
for e in [0,1,32,33,34,100,400]:
    a=u[e]; bb=u[e+1]; hh=bb-a
    mm=a+hh*(xg+1)/2; wt=hh*wg/2
    i8=np.sum(wt*W(mm))
    mm2=a+hh*(np.polynomial.legendre.leggauss(64)[0]+1)/2; wt2=hh*np.polynomial.legendre.leggauss(64)[1]/2
    i64=np.sum(wt2*W(mm2))
    ms=0.5*(a+bb)
    isimp=(hh/6)*(W(a)+4*W(ms)+W(bb))
    print('e=%d a=%.6g h=%.3g 8pt=%.8e 64pt=%.8e simp=%.8e relsimp=%.2e'%(e,a,hh,i8,i64,isimp,(isimp-i64)/i64))
