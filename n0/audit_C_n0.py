"""n0/audit_C_n0.py -- independent recomputation of the model term
Theta_K = - sum_{k=1}^{Kmax} S(kN) J(k) for the n0 pair,
by piecewise Gauss-Legendre (4/8 pt) in x — a different method from rig2
(exact antiderivatives + binomial moments). S(N), R(k) exact rational.
"""
import numpy as np, math, json, sys
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 40
PAIR = sys.argv[1] if len(sys.argv)>1 else 'n0/pair_90014_bg60p1.npz'
z = np.load(PAIR)
N=int(z['N']); bn=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']; Kmax=int(z['Kmax'])
bg=float(un[-1]); print('N',N,'Kmax',Kmax,'bg',bg,'nb',len(bn),'ng',len(un), flush=True)

def factor(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

Pmax=2*10**6
bs=np.ones(Pmax+1,bool); bs[:2]=False
for i in range(2,int(Pmax**0.5)+1):
    if bs[i]: bs[i*i::i]=False
pr=np.nonzero(bs)[0]; pr=pr[pr>2]
L=math.fsum(np.log1p(-1.0/(pr.astype(float)-1.0)**2).tolist())
tail=1.0/Pmax+1.0/Pmax**2
C2lo=math.exp(L-tail); C2hi=math.exp(L+1e-15)
facN=factor(N); rat=Fraction(1)
for p in facN:
    if p>2: rat*=Fraction(p-1,p-2)
Slo=2*C2lo*rat.numerator/rat.denominator; Shi=2*C2hi*rat.numerator/rat.denominator
print('S(N) in [',repr(Slo),',',repr(Shi),']', flush=True)

R=[Fraction(1)]*(Kmax+1)
for k in range(1,Kmax+1):
    fk=factor(k); r=Fraction(1)
    for p in fk:
        if p>2 and N%p!=0: r*=Fraction(p-1,p-2)
    R[k]=r

ubn=bn/N
u0=bn[0]/N; u1=bn[-1]/N
print('f support u in [',u0,',',u1,']', flush=True)

def J_of_k(k, ngl):
    xg,wg=np.polynomial.legendre.leggauss(ngl)
    t=(xg+1)/2; w=wg/2
    # branch A: x = k+u
    xA=np.sort(np.concatenate(([k+u0,k+u1], k+ubn[1:-1])))
    jl=np.searchsorted(un,k+u0,'left'); jr=np.searchsorted(un,k+u1,'right')
    xA=np.union1d(xA, un[jl:jr])
    h=np.diff(xA); x1=xA[:-1]
    acc=np.zeros(ngl)
    for q in range(ngl):
        xx=x1+h*t[q]
        fu=np.interp(xx-k, ubn, c); ps=np.interp(xx, un, d)
        acc[q]=float(np.sum(w[q]*(fu*np.sqrt(xx)*ps)*h))
    # branch B: x=k-u
    xB=np.sort(np.concatenate(([k-u1,k-u0], k-ubn[1:-1])))
    jl=np.searchsorted(un,k-u1,'left'); jr=np.searchsorted(un,k-u0,'right')
    xB=np.union1d(xB, un[jl:jr])
    h=np.diff(xB); x1=xB[:-1]
    accB=np.zeros(ngl)
    for q in range(ngl):
        xx=x1+h*t[q]
        fu=np.interp(k-xx, ubn, c); ps=np.interp(xx, un, d)
        accB[q]=float(np.sum(w[q]*(fu*np.sqrt(xx)*ps)*h))
    return math.fsum(acc.tolist())-math.fsum(accB.tolist())

J4=[]; J8=[]
for k in range(1,Kmax+1):
    J4.append(J_of_k(k,4)); J8.append(J_of_k(k,8))
J4=np.array(J4); J8=np.array(J8)
print('max |J4-J8| =',np.max(np.abs(J4-J8)),' sum|J| =',np.abs(J8).sum(), flush=True)
Rf=np.array([float(x) for x in R[1:]])
sumRJ4=math.fsum((Rf*J4).tolist()); sumRJ8=math.fsum((Rf*J8).tolist())
print('sum R(k)J(k)  (GL4) =',repr(sumRJ4), flush=True)
print('sum R(k)J(k)  (GL8) =',repr(sumRJ8), flush=True)
print('rig2 value          = -0.0043930287732338261  (rig2 err bound 6.56e-10)', flush=True)
print('diff GL8 vs rig2    =', sumRJ8-(-0.0043930287732338261), flush=True)
print('sum |R(k)J(k)| =',math.fsum(np.abs(Rf*J8).tolist()), flush=True)
print('sum |J(k)|     =',math.fsum(np.abs(J8).tolist()), flush=True)
m_lo=sumRJ8-1e-12; m_hi=sumRJ8+1e-12
tK=[-(Shi*m_hi if m_hi>0 else Shi*m_lo), -(Slo*m_lo if m_lo>0 else Slo*m_hi)]
print('Theta_K in [',repr(tK[0]),',',repr(tK[1]),']  rig2 [0.0058003423105026, 0.0058003498423174]', flush=True)
json.dump(dict(sumRJ=sumRJ8, sumRJ4=sumRJ4, S=[Slo,Shi], ThetaK=tK,
               sum_abs_RJ=float(math.fsum(np.abs(Rf*J8).tolist())),
               sum_abs_J=float(math.fsum(np.abs(J8).tolist()))),
          open('n0/audit_C_result.json','w'), indent=1)
print('saved n0/audit_C_result.json', flush=True)
