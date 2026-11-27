
import numpy as np, math
import ll_core as L
N = 194; p = 97
phi = lambda u: math.sin(3*math.pi*u)**4 if 1/3 <= u <= 2/3 else 0.0
M = 3*N
Lam = np.zeros(M+1)
for q in L.primes_upto(M):
    pk = q; lq = math.log(q)
    while pk <= M:
        Lam[pk] = lq; pk *= q
n = np.arange(1, M+1)
ph = np.array([phi(x/N) for x in n])
sel = (ph > 0) & (np.gcd(n, N) == 1)          # (n,N)=1  <-- the missing restriction
ns = n[sel]; Ls = Lam[1:M+1][sel]; ws = ph[sel]
CHI, js = L.char_table(p)
chi_n = CHI[:, (ns % p) - 1]
Pchi = (Ls[None, :]*ws[None, :]) @ np.conj(chi_n).T / math.sqrt(N)
PN = float(2.0/(p-1)*np.sum(np.abs(Pchi)**2))
D = 0.3218878581
print(f"n in support with (n,N)=1: {len(ns)} (from {ns.min()} to {ns.max()}; excluded {len(n)-len(ns)} multiples)")
print(f"P(N) = (2/phi) sum |P_chi|^2 = {PN:.10f}")
print(f"D(N) - P(N) = {D - PN:.10f}    (route-a G_brute = 0.0036298875)")
