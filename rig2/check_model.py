
"""rig2/check_model.py -- 独立对拍模型项: 用 h7 的 3 点 Gauss (b 单元) 求积对选定 k 直接算
   -S(kN) J(k) = -S(N) R(k) J(k), 与 rig2 的逐段精确原函数结果比较.
"""
import sys, numpy as np, math
sys.path.insert(0,'.'); sys.path.insert(0,'rig2')
from lib_rig import *
from lib_rig import _pw_int
import lib_rig as LR
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); bg=float(z['bg']); ag=float(z['ag']); Kmax=int(z['Kmax'])
nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
Fm=np.asarray(nodes,dtype=np.float64); cvec=np.asarray(c,dtype=np.float64)
Gu=np.asarray(un,dtype=np.float64); dvec=np.asarray(d,dtype=np.float64)
Fu=Fm/N
nz=np.nonzero(np.abs(cvec)>0)[0]; i0=max(int(nz[0])-1,0); i1=min(int(nz[-1])+1,len(cvec)-1)
Fu_s=Fu[i0:i1+1]; cu_s=cvec[i0:i1+1]
nz2=np.nonzero(np.abs(dvec)>0)[0]; j0=max(int(nz2[0])-1,0); j1=min(int(nz2[-1])+1,len(dvec)-1)
Gu_s=Gu[j0:j1+1]; du_s=dvec[j0:j1+1]
sf=np.diff(cu_s)/np.diff(Fu_s); sg=np.diff(du_s)/np.diff(Gu_s)
C2 = c2_interval(200000)   # 只为 S 的口径, 精度够
d14,S14 = delta_N_interval(N, C2)
Sf = (float(S14.a)+float(S14.b))/2
# h7 的 pweights (float)
def pweights(u):
    j=int(np.searchsorted(Gu,u))-1; j=min(max(j,0),len(Gu)-2); h=Gu[j+1]-Gu[j]; t=(u-Gu[j])/h
    out=[]
    if dvec[j]!=0.0 or True: out.append((j,1.0-t))
    out.append((j+1,t))
    return out
xg,wg=np.polynomial.legendre.leggauss(3)
def h7_model_k(k):
    Sk = Sf*ratio_S(k,N)
    tot=0.0
    for e in range(len(Fm)-1):
        a=Fm[e]; h=Fm[e+1]-a; t=(xg+1)/2; m=a+h*t; wt=h*wg/2
        wb0=(1-t); wb1=t
        for jb,ww in ((e,wb0),(e+1,wb1)):
            if jb<0 or jb>=len(cvec): continue
            fv=cvec[jb]; 
            if fv==0.0: continue
            for q in range(len(m)):
                if ww[q]==0.0: continue
                for sign,uu in ((1.0, k+m[q]/N), (-1.0, k-m[q]/N)):
                    if uu<=ag or uu>=bg: continue
                    psi=0.0
                    for j,w in pweights(uu): psi += w*dvec[j]
                    val = -(Sk/N)*wt[q]*ww[q]*sign*math.sqrt(uu)*psi
                    tot += fv*val
    return tot
ks=[1,2,3,4,5,6,10,20,50,100,150,200,250]
print(' k    h7-3Gauss         rig2-exact        diff')
mx=0.0
for k in ks:
    mh = h7_model_k(k)
    xA = k + Fu_s
    jl = np.searchsorted(Gu_s, xA[0], 'left'); jr = np.searchsorted(Gu_s, xA[-1], 'right')
    vA,_ = _pw_int(np.union1d(xA, Gu_s[jl:jr]), Fu_s, cu_s, sf, Gu_s, du_s, sg, 'A', k)
    xB = k - Fu_s[::-1]
    jl = np.searchsorted(Gu_s, xB[0], 'left'); jr = np.searchsorted(Gu_s, xB[-1], 'right')
    vB,_ = _pw_int(np.union1d(xB, Gu_s[jl:jr]), Fu_s, cu_s, sf, Gu_s, du_s, sg, 'B', k)
    mr = -Sf*ratio_S(k,N)*(vA-vB)
    mx=max(mx,abs(mh-mr))
    print('%4d  %+.12e  %+.12e  %.2e'%(k,mh,mr,mh-mr))
print('max |diff| = %.2e'%mx)
