import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import ll_core as L
from riesz import phi, c_phi, sigma_ser, G_arith
N=194; kind="sin4"; p=97
CHI,js = L.char_table(p); phiN=float(p-1)
def Lam(n):
    m,q,e=n,2,0
    while q*q<=m:
        if m%q==0:
            while m%q==0: m//=q; e+=1
            break
        q+=1
    if e==0 and n>1: return float(np.log(n))
    if m==1: return float(np.log(q))
    return 0.0
ns=[n for n in range(1,N) if 1/3 < n/N < 2/3]
Pchi=np.zeros(len(js),dtype=complex); Dsum=0.0
for n in ns:
    lam=Lam(n)
    if lam==0: continue
    r=n%p
    if r==0: continue            # chi(n)=0
    cvec=CHI[:,r-1]
    Pchi += lam*cvec*phi(np.array([n/N]),kind)[0]
    if n%2==1:  Dsum += lam**2*phi(np.array([n/N]),kind)[0]**2
Pchi/=np.sqrt(N)
Pp=(2.0/phiN)*np.sum(np.abs(Pchi)**2); Dp=Dsum/N
c=c_phi(kind); S=sigma_ser(N); G=G_arith(N,kind)
print("P(N)=%.12f  D(N)=%.12f  D-P=%.12f  G(brute)=%.12f  diff=%.2e"%(Pp,Dp,Dp-Pp,G,abs(Dp-Pp-G)))
print("c_phi*S=%.12f  target cS-G=%.12f"%(c*S,c*S-G))
print("expected <D>+<K> = D(N)-c_phiS = %.12f"%(Dp-c*S))
print("exact target = P(N) - (D(N)-c_phiS) = %.12f"%(Pp-(Dp-c*S)))
