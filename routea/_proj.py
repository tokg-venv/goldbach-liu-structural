import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import ll_core as L
from riesz import phi, c_phi, sigma_ser, G_arith
N=194; kind="sin4"; p=97
CHI,js = L.char_table(p); phiN=float(p-1)
# P_chi = sum_n Lambda(n) chi(n) Phi(n/N)/sqrt(n),  Phi = sqrt(u) phi(u) => Phi/n^{1/2} = Lambda(n) chi(n) phi(n/N)
# (since Phi(n/N)/sqrt(n) = sqrt(n/N)phi(n/N)/sqrt(n) = phi(n/N)/sqrt(N))
# but paper (2.4): P_chi = (1/sqrt N) sum_n Lambda(n)chi(n) phi(n/N). So
def Lam(n):
    m,q,e=n,2,0
    while q*q<=m:
        if m%q==0:
            while m%q==0: m//=q; e+=1
            break
        q+=1
    if e==0 and n>1: return np.log(n)
    if m==1: return np.log(q)
    return 0.0
ns = np.arange(int(np.floor(N/3))+1, int(np.ceil(2*N/3))+1)
ns = [n for n in ns if 1/3 < n/N < 2/3]
print("n range:", ns[0], ns[-1], "count", len(ns))
Pchi = np.zeros(len(js), dtype=np.complex128)
for n in ns:
    lam=Lam(n)
    if lam==0: continue
    Pchi += lam*CHI[:, (n % p)-1]*phi(np.array([n/N]),kind)[0]
Pchi /= np.sqrt(N)
P_proj = (2.0/phiN)*np.sum(np.abs(Pchi)**2)
# D(N) = (1/N) sum_{(n,N)=1} Lambda^2(n) phi^2(n/N)
Dproj=0.0
for n in ns:
    if n % 2 == 0 or n % p == 0: continue
    lam=Lam(n)
    Dproj += lam**2*phi(np.array([n/N]),kind)[0]**2
Dproj/=N
c=c_phi(kind); S=sigma_ser(N); G=G_arith(N,kind)
print("P(N) projection  =", P_proj)
print("D(N) diagonal    =", Dproj)
print("G(N) brute       =", G, "  check D-P =", Dproj-P_proj)
print("c_phi*S          =", c*S)
print("D(N)-c_phiS      =", Dproj-c*S)
print("TARGET c*S-G     =", c*S-G)
print("=> P(N)+D(N)-cS  =", P_proj+Dproj-c*S, "  (should equal target? P+(-(D-cS))?)")
print("NOTE: <Tv,v>=P-D-K=(P(N))-(D(N)-cS) => D+K must equal D(N)-c_phi S =", Dproj-c*S)
