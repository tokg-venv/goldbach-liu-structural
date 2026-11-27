
import sys, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
from lib_rig import _pw_int
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); bg=float(z['bg']); nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']; Kmax=int(z['Kmax'])
Fm = np.asarray(nodes,dtype=np.float64); cvec=np.asarray(c); Gu=np.asarray(un); dvec=np.asarray(d)
Fu=Fm/N
nz=np.nonzero(np.abs(cvec)>0)[0]; i0=max(int(nz[0])-1,0); i1=min(int(nz[-1])+1,len(cvec)-1)
Fu_s=Fu[i0:i1+1]; cu_s=cvec[i0:i1+1]
nz2=np.nonzero(np.abs(dvec)>0)[0]; j0=max(int(nz2[0])-1,0); j1=min(int(nz2[-1])+1,len(dvec)-1)
Gu_s=Gu[j0:j1+1]; du_s=dvec[j0:j1+1]
sf=np.diff(cu_s)/np.diff(Fu_s); sg=np.diff(du_s)/np.diff(Gu_s)
def R(k):
    r=1.0
    x=k
    p=2
    while x>1:
        if x%p==0:
            if p>2: r*= (p-1.0)/(p-2.0)
            while x%p==0: x//=p
        p+=1
    return r
Js=[]
for k in range(1,Kmax+1):
    xA=k+Fu_s; jl=np.searchsorted(Gu_s,xA[0],'left'); jr=np.searchsorted(Gu_s,xA[-1],'right')
    bpsA=np.union1d(xA,Gu_s[jl:jr]); vA,SA=_pw_int(bpsA,Fu_s,cu_s,sf,Gu_s,du_s,sg,'A',k)
    xB=k-Fu_s[::-1]; jl=np.searchsorted(Gu_s,xB[0],'left'); jr=np.searchsorted(Gu_s,xB[-1],'right')
    bpsB=np.union1d(xB,Gu_s[jl:jr]); vB,SB=_pw_int(bpsB,Fu_s,cu_s,sf,Gu_s,du_s,sg,'B',k)
    Js.append((k,vA,vB,vA-vB,SA+SB))
Js=np.array(Js)
print('sum J =', Js[:,3].sum(), ' sum|J|=', np.abs(Js[:,3]).sum())
Rv=np.array([R(k) for k in range(1,Kmax+1)])
print('sum R*J =', (Rv*Js[:,3]).sum(), 'sum |R*J|=', np.abs(Rv*Js[:,3]).sum(), 'maxR', Rv.max())
print('S(N)*sumRJ =', 1.3205110452903417*(Rv*Js[:,3]).sum(), '   h7 model=-0.0034720535')
print('err bound sum =', Js[:,4].sum())
# 打印前几个与非零大的 k
for row in Js[:10]:
    print('k=%3d vA=%+.6e vB=%+.6e J=%+.6e S=%+.2e R=%.3f'%(row[0],row[1],row[2],row[3],row[4],R(int(row[0]))))
idx=np.argsort(-np.abs(Js[:,3]))[:12]
print('largest |J|:')
for i in idx:
    print('k=%3d J=%+.6e R=%.3f R*J=%+.6e'%(Js[i,0],Js[i,3],Rv[i],Rv[i]*Js[i,3]))