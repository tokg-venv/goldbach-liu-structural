"""advB/audit_C.py -- independent recomputation of the model term
Theta_K = - sum_{k=1}^{Kmax} S(kN) J(k),   J(k) = int f(u)[g(u+k)-g(k-u)] du
with f(u)=b(Nu) (P1), g(u)=sqrt(u) psi(u) (psi P1), data from the npz.

Method (different from rig2, which used exact antiderivatives + binomial moments):
  per k, breakpoints = {k +- bn/N} union {un nodes in range}; on each segment
  f and psi are linear; use 4-point and 8-point Gauss-Legendre directly in x
  with substitution x = x1 + h*t (compared, to show convergence).
S(kN) and R(k) computed with exact rational arithmetic.
"""
import numpy as np, math, json
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 40
z = np.load('rig2/data/pair_bg400.npz')
N=int(z['N']); bn=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']; Kmax=int(z['Kmax'])
bg=float(un[-1]); print('N',N,'Kmax',Kmax,'bg',bg,'nb',len(bn))

def factor(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

# ---- C_2 and S(N) (independent of audit_A; same product but re-derived) ----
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
print('S(N) in [',repr(Slo),',',repr(Shi),']  (rig2 [1.3205110452903415,1.3205123658033675])')

# ---- R(k) = S(kN)/S(N) exact ----
R=[Fraction(1)]*(Kmax+1)
Rmp=[mp.mpf(1)]*(Kmax+1)
for k in range(1,Kmax+1):
    fk=factor(k); r=Fraction(1)
    for p in fk:
        if p>2 and N%p!=0: r*=Fraction(p-1,p-2)
    R[k]=r
    Rmp[k]=mp.mpf(r.numerator)/mp.mpf(r.denominator)

ubn=bn/N
Fu=ubn
u0=bn[0]/N; u1=bn[-1]/N
print('f support u in [',u0,',',u1,']')

def J_of_k(k, ngl):
    xg,wg=np.polynomial.legendre.leggauss(ngl)
    t=(xg+1)/2; w=wg/2
    total=0.0; err=0.0
    # branch A: x = k+u, u in (u0,u1); f(u), psi(x)
    xA=np.sort(np.concatenate(([k+u0,k+u1], k+Fu[1:-1])))
    jl=np.searchsorted(un,k+u0,'left'); jr=np.searchsorted(un,k+u1,'right')
    xA=np.union1d(xA, un[jl:jr])
    h=np.diff(xA); x1=xA[:-1]
    acc=0.0; acc8=0.0
    for q in range(ngl):
        xx=x1+h*t[q]
        fu=np.interp(xx-k, ubn, c); ps=np.interp(xx, un, d)
        acc += w[q]*(fu*np.sqrt(xx)*ps)*h
    # branch B: x=k-u, x in (k-u1,k-u0); f(k-x), psi(x)
    xB=np.sort(np.concatenate(([k-u1,k-u0], k-Fu[1:-1])))
    jl=np.searchsorted(un,k-u1,'left'); jr=np.searchsorted(un,k-u0,'right')
    xB=np.union1d(xB, un[jl:jr])
    h=np.diff(xB); x1=xB[:-1]
    accB=0.0
    for q in range(ngl):
        xx=x1+h*t[q]
        fu=np.interp(k-xx, ubn, c); ps=np.interp(xx, un, d)
        accB += w[q]*(fu*np.sqrt(xx)*ps)*h
    return math.fsum(acc.tolist())-math.fsum(accB.tolist())

J4=[]; J8=[]
for k in range(1,Kmax+1):
    J4.append(J_of_k(k,4)); J8.append(J_of_k(k,8))
J4=np.array(J4); J8=np.array(J8)
print('max |J4-J8| =',np.max(np.abs(J4-J8)),' sum|J| =',np.abs(J8).sum())
Rf=np.array([float(x) for x in R[1:]])
sumRJ4=math.fsum((Rf*J4).tolist()); sumRJ8=math.fsum((Rf*J8).tolist())
print('sum R(k)J(k)  (GL4) =',repr(sumRJ4))
print('sum R(k)J(k)  (GL8) =',repr(sumRJ8))
print('rig2/h7            = 0.0026030998935762635  (rig2 err bound 2.33e-9)')
print('diff GL8 vs rig2 =', sumRJ8-0.0026030998935762635)
print('sum |R(k)J(k)| =',math.fsum(np.abs(Rf*J8).tolist()),' (rig2 0.0034515077207652126)')
print('sum |J(k)|     =',math.fsum(np.abs(J8).tolist()),' (rig2 0.0027452884640893657)')
# Theta_K interval: S in [Slo,Shi], model = S*sumRJ, sumRJ uncertainty ~ 1e-13
m_lo=sumRJ8-1e-12; m_hi=sumRJ8+1e-12
tK=[-Shi*m_hi, -Slo*m_lo]
print('Theta_K in [',repr(tK[0]),',',repr(tK[1]),']  rig2 [-0.003437428674920111,-0.0034374190854334205]')
json.dump(dict(sumRJ=sumRJ8, sumRJ4=sumRJ4, S=[Slo,Shi], ThetaK=tK,
               sum_abs_RJ=float(math.fsum(np.abs(Rf*J8).tolist())),
               sum_abs_J=float(math.fsum(np.abs(J8).tolist()))),
          open('advB/C_result.json','w'), indent=1)
