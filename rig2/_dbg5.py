
import sys, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
import lib_rig as LR
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); nodes=z['nodes_bn']; c=z['c']
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
p = 2*al; q = 2*dl
pq = p + q; C0u = float((pq*pq + p + q + q*q).b)
ivn=[IV.mpf(float(x)) for x in nodes]; ivc=[IV.mpf(float(x)) for x in c]
def kappa(m): return m**p/(1+m**(-q))
def kappap(m): return kappa(m)*(p/m + q/(m*(m**q+1)))
xg,wg=np.polynomial.legendre.leggauss(16)
al_f=float((al.a+al.b)/2); dl_f=float((dl.a+dl.b)/2); pf=2*al_f; qf=2*dl_f
def kapf(m): return m**pf/(1.0+m**(-qf))
bad=[]
for e in range(len(nodes)-1):
    a=ivn[e]; b=ivn[e+1]; La=ivc[e]; Lb=ivc[e+1]
    h=b-a; s=(Lb-La)/h; alpha=(La-a*s)/2; beta=-s/2; mid=(a+b)/2; Lm=alpha+beta*mid
    I1 = alpha*alpha*h + alpha*beta*(b*b-a*a) + beta*beta*(b**3-a**3)/3
    I1c = (alpha*alpha*((b*b-a*a)/2 - mid*h)
           + 2*alpha*beta*((b**3-a**3)/3 - mid*(b*b-a*a)/2)
           + beta*beta*((b**4-a**4)/4 - mid*(b**3-a**3)/3))
    I2 = Lm*Lm*h**3/12 + beta*beta*h**5/80
    km=kappa(mid); kp=kappap(mid); kb=kappa(b)
    err = 0.5*IV.mpf(C0u)*kb/(a*a)*I2
    val = km*I1 + kp*I1c
    # 直接 16 点 Gauss
    af=float(a.a.a); bf=float(b.b.a); La_f=float(La.a.a); Lb_f=float(Lb.a.a)
    hf=bf-af; sf=(Lb_f-La_f)/hf
    mm=af+hf*(xg+1)/2; wt=hf*wg/2
    L=(La_f+sf*(mm-af))/2 - mm*sf
    direct=float(np.sum(wt*kapf(mm)*L*L))
    diff = float(val.a)-direct
    errv = float(err.b)
    if abs(diff) > 3*errv + 1e-12*abs(direct):
        bad.append((e,af,hf,direct,diff,errv))
print('bad elements:',len(bad))
for row in bad[:15]:
    print('e=%4d a=%.5g h=%.5g direct=%.6e diff=%.3e err=%.3e'%row)
# 统计
if len(bad)==0: print("all elements within error bound")
