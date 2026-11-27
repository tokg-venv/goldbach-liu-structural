
import numpy as np, math
import ll_core as L
N = 194
phi = lambda u: math.sin(3*math.pi*u)**4 if 1/3 <= u <= 2/3 else 0.0
M = 3*N
Lam = np.zeros(M+1)
for q in L.primes_upto(M):
    pk = q; lq = math.log(q)
    while pk <= M:
        Lam[pk] = lq; pk *= q
n = np.arange(1, M+1)
Lamn = Lam[1:M+1]
ph = np.array([phi(x/N) for x in n])
m = (ph > 0) & (Lamn > 0) & (np.gcd(n, N) == 1)
D = float(np.sum(Lamn[m]**2*ph[m]**2))/N
us = np.linspace(1/3, 2/3, 200001)
cphi = float(np.trapezoid(np.array([phi(u)**2 for u in us]), us))
S = L.S_ser(N)
print(f"D(N)        = {D:.10f}")
print(f"c_phi       = {cphi:.10f}   (35/384 = {35/384:.10f})")
print(f"S(N)        = {S:.10f}")
print(f"c_phi S     = {cphi*S:.10f}")
print(f"D - c_phi S = {D - cphi*S:.10f}")
