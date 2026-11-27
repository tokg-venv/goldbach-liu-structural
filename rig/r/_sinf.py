import sys, math, numpy as np
sys.path.insert(0,'rig/r'); import profiles as PR

# genuine C^inf monotone flat step: S(x) = Int_0^x exp(-1/(y(1-y))) dy / Int_0^1 ...
xg = np.linspace(0.0,1.0,40001)
wgt = np.exp(-1.0/(xg*(1.0-xg)))
F = np.concatenate([[0.0], np.cumsum(0.5*(wgt[1:]+wgt[:-1])*np.diff(xg))]); F/=F[-1]
wgt = wgt/F[-1]
def S(x, deriv=False):
    x=np.asarray(x,dtype=float)
    return np.interp(x, xg, wgt if deriv else F)
Prof = PR.Profile('Sinf', S)
N,a,b=194,0.06,0.125
n2=PR.norm2(Prof,N,a,b,ngl=600)
st=PR.tail_stats(Prof,N,a,b,Tmax=400.0,dt=0.1,ngl=600)
print('Sinf(C^inf step) norm2=%.6f norm=%.5f tot=%.4f inside|t|<10:%.3f 20:%.3f 40:%.3f 80:%.3f 160:%.4f'%(
    n2,math.sqrt(n2),st['total'],st['tail'][10],st['tail'][20],st['tail'][40],st['tail'][80],st['tail'][160]))
# also examine route-d GFun shape: is it monotone?
import os; sys.path.insert(0,os.path.join(os.getcwd(),'certify')); import riesz_f as RF
G=RF.GFun(); us=np.linspace(0.8,1.2,17)
print('route-d GFun g values on [0.8,1.2]:')
print(' '.join('%.3f'%G.g(np.array([u]))[0] for u in us))
print('S1 (smoothstep) values:'); P=PR.build_profiles(); G1=P['S1']
print(' '.join('%.3f'%G1.g(np.array([u]))[0] for u in us))
