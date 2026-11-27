
import sys, numpy as np, math
sys.path.insert(0,'.')
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); un=z['un']; d=z['d']
al_f = 1.0/math.log(N); be=0.125
exec(open('h7/lib2.py').read())
Mg,_=build_Mg(un,N,al_f,be)
dint=d[1:-1]
u=np.asarray(un,dtype=np.float64); dd=np.asarray(d,dtype=np.float64)
ne=len(u)-1; nd=len(u)-2
xg,wg=np.polynomial.legendre.leggauss(8)
def s_of(e):
    a=u[e]; h=u[e+1]-a; t=(xg+1)/2
    uu=a+h*t; wt=h*wg/2
    return np.sum(wt*W_fun(uu,N,al_f,be))/(2*math.pi*h*h)
# 检查 s form vs ab 对角关系
qa=0.0
for e in range(ne):
    se=s_of(e); x0 = dint[e-1] if e>=1 else 0.0; x1 = dint[e] if e<=nd-1 else 0.0
    qa += se*(x1-x0)**2
print('explicit element sum =', repr(qa))
y=Mg[0]*dint; y[:-1]+=Mg[1][:-1]*dint[1:]; y[1:]+=Mg[1][:-1]*dint[:-1]
print('band quad =', repr(float(dint@y)))
# 检查若干元素的 s
for e in [0,1,2,100,5000,100000,500000,1010247,1010248]:
    print('e=%d s_form=%.6e s_ab=-Mg1[%d]='%(e,s_of(e),e-1), (-Mg[1][e-1] if 0<=e-1<nd else None))
