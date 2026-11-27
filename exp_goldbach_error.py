
import numpy as np, math, json
from scipy.integrate import quad

M = 2_000_000
def mangoldt(M):
    is_comp = np.zeros(M+1, dtype=bool)
    for i in range(2, int(M**0.5)+1):
        if not is_comp[i]:
            is_comp[i*i::i] = True
    primes = np.nonzero(~is_comp)[0]
    primes = primes[primes >= 2]
    Lam = np.zeros(M+1, dtype=np.float64)
    Lam[primes] = np.log(primes.astype(np.float64))
    for p in primes[primes <= int(M**0.5)]:
        pk = p*p
        lp = math.log(p)
        while pk <= M:
            Lam[pk] += lp
            pk *= p
    return Lam
Lam = mangoldt(M)

K = 1.5*math.pi
def phi_w(u):
    u = np.asarray(u, dtype=np.float64)
    out = np.zeros_like(u)
    m = (u > 1/3) & (u < 2/3)
    out[m] = np.cos(K*(u[m]-0.5))**2
    return out

cphi, _ = quad(lambda x: float(phi_w(np.array([x]))[0])**2, 1/3, 2/3, limit=400)
C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423

def sing_series(N):
    n = N; s = 1.0; d = 2
    while d*d <= n:
        if n % d == 0:
            while n % d == 0: n //= d
            if d > 2: s *= (d-1.0)/(d-2.0)
        d += 1 if d == 2 else 2
    if n > 2: s *= (n-1.0)/(n-2.0)
    return 2*C2*s

def G_of(N):
    n = np.arange(1, N, dtype=np.int64)
    m = N - n
    w = phi_w(n/N)*phi_w(m/N)
    idx = np.nonzero(w > 1e-14)[0]
    n = n[idx]; m = m[idx]; w = w[idx]
    keep = np.gcd(n, N) == 1
    n = n[keep]; m = m[keep]; w = w[keep]
    return float(np.sum(Lam[n]*Lam[m]*w)/N), int(len(n))

print("c_phi =", cphi)
res = []
Ns = [10000, 20000, 50000, 100000, 200000, 500000, 1000000, 2000000]
for N in Ns:
    S = sing_series(N); G, cnt = G_of(N); cS = cphi*S; e = G - cS
    L = math.log(N); delta = math.sqrt(S/N)*L**1.5
    print(f"N={N:>8} S={S:6.3f} G={G:.9f} cS={cS:.9f} err={e:+.3e} |err|sqrtN/logN={abs(e)*math.sqrt(N)/L:.4f} err/delta={e/delta:+.3f} pairs={cnt}")
    res.append(dict(N=N,S=S,G=G,err=e,delta=delta,ratio=e/delta,scaled=e*math.sqrt(N)/L))
json.dump(res, open('/tmp/res.json','w'))
