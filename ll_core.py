"""
ll_core.py -- shared, validated numerical core for the Li-Liu operator study.
Self-test:  ./.venv/bin/python ll_core.py
"""
import numpy as np, math
from fractions import Fraction
from scipy.special import gamma as Gamma
import mpmath as mp
mp.mp.dps = 25

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423

_PRIMES = {}
def primes_upto(n):
    n = int(n)
    if n in _PRIMES: return _PRIMES[n]
    s = np.ones(n+1, bool); s[:2] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = False
    out = np.nonzero(s)[0]; _PRIMES[n] = out; return out

def _bernoulli(m):
    B = [Fraction(0)]*(m+1); B[0] = Fraction(1)
    for n in range(1, m+1):
        B[n] = -sum(Fraction(math.comb(n+1, k))*B[k] for k in range(n))/Fraction(n+1)
    return B
_B = _bernoulli(64)

def hurwitz(s, a, N=64, K=20):
    a = np.asarray(a, dtype=np.complex128)
    tot = np.zeros_like(a)
    for n in range(N):
        tot += (a+n)**(-s)
    w = a+N
    tot += w**(1-s)/(s-1) + 0.5*w**(-s)
    rs = np.ones_like(a)
    for k in range(1, K+1):
        m = 2*k-1
        rs = np.full_like(a, s) if k == 1 else rs*(s+(m-2))*(s+(m-1))
        tot += float(_B[2*k])/math.factorial(2*k)*rs*w**(-s-2*k+1)
    return tot

def hurwitz_d(s, a, h=1e-6):
    return (hurwitz(complex(s)+h, a)-hurwitz(complex(s)-h, a))/(2*h)

def zeta_c(w):
    return complex(hurwitz(complex(w), np.array([1.0]))[0])

def primitive_root(p):
    def order(g):
        o, x = 1, g
        while x != 1:
            x = (x*g) % p; o += 1
        return o
    for g in range(2, p):
        if order(g) == p-1: return g
    raise RuntimeError

def char_table(p):
    g = primitive_root(p)
    logt = np.zeros(p, dtype=np.int64); x = 1
    for k in range(p-1):
        logt[x] = k; x = (x*g) % p
    js = [j for j in range(p-1) if j % 2 == 1]
    a = np.arange(1, p)
    CHI = np.exp(2j*np.pi*np.outer(js, logt[a])/(p-1))
    return CHI, js

def g_chi(s, p, CHI):
    av = np.arange(1, p)/p
    Z = hurwitz(0.5+s, av); Zd = hurwitz_d(0.5+s, av)
    L = (p**(-(0.5+s)))*(CHI @ Z)
    Lp = (p**(-(0.5+s)))*(CHI @ Zd) - math.log(p)*L
    return Lp/L

def S_ser(N):
    n = int(N); out = 1.0
    for p in primes_upto(int(math.isqrt(n))+1):
        if n % p == 0:
            while n % p == 0: n //= p
            if p > 2: out *= (p-1)/(p-2)
    if n > 2: out *= (n-1)/(n-2)
    return 2*C2*out

_XP = 3.0e5
_PR_XP_o = primes_upto(int(_XP)); _PR_XP_o = _PR_XP_o[_PR_XP_o > 2]
_LPR = np.log(_PR_XP_o.astype(float))

def _tail_int(X, w, npts=2000, V=None):
    c, t = w.real, w.imag
    if V is None: V = 40.0/max(c, 1e-6)
    v = np.linspace(0.0, V, npts)
    f = np.exp(-complex(c, t)*v)/(math.log(X)+v)
    return X**(-complex(c, t))*np.trapezoid(f, v)

def log_P_N(w, N, X=_XP):
    wc = complex(w); tot = 0.0
    for p, lp in zip(_PR_XP_o, _LPR):
        if N % p:
            tot += np.log1p(p**(-wc)/(p-2))
    return tot + _tail_int(X, wc) - 0.5*_tail_int(X, 2*wc)

def P_N(w, N):
    return np.exp(log_P_N(w, N))

def _mu(n):
    k = n; cnt = 0; d = 2
    while d*d <= k:
        if k % d == 0:
            k //= d; cnt += 1
            if k % d == 0: return 0
        d += 1
    if k > 1: cnt += 1
    return -1 if cnt % 2 else 1

def _c_coeffs(M=24):
    return [sum(_mu(l)*l for l in range(1, m+1) if m % l == 0) for m in range(1, M+1)]
C_COEFF = _c_coeffs(24)

_PR_SMALL = primes_upto(100000)
_LP2_SMALL = np.log(_PR_SMALL.astype(float))**2

def _Psi_series(s_arr):
    s_arr = np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    out = np.zeros_like(s_arr)
    # for large Re s only the first two primes matter (2^{-s}, 3^{-s}); avoid under/overflow
    big = s_arr.real > 30
    if np.any(big):
        sb = s_arr[big]
        out[big] = 0.4804530139182014*2.0**(-sb)*0 + np.log(2.0)**2*2.0**(-sb) + np.log(3.0)**2*3.0**(-sb)
        s_arr = s_arr.copy(); s_arr[big] = 1000.0
    for i in range(0, len(_PR_SMALL), 2000):
        p = _PR_SMALL[i:i+2000].astype(np.complex128)
        x = p[None, :]**(-s_arr[:, None])
        out += (_LP2_SMALL[i:i+2000][None, :]*x/(1-x)**2).sum(axis=1)
    X = float(_PR_SMALL[-1])
    for k in range(len(s_arr)):
        s = s_arr[k]
        if s.real < 30:
            out[k] += X**(1-s)*(math.log(X)/(s-1) + 1/(s-1)**2)
    return out

def _Psi_mp(s):
    z = mp.zeta(s); z1 = mp.zeta(s, derivative=1); z2 = mp.zeta(s, derivative=2)
    return complex(z2/z - (z1/z)**2)

def _rm_small_primes(w_arr, N):
    """subtract prime powers p|N (and p=2 when N is even) from the full D sum."""
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w_arr)
    ps = [2]
    if N:
        n = int(N)
        for q in primes_upto(int(math.isqrt(n))+1):
            if n % q == 0:
                while n % q == 0: n //= q
                if q not in ps: ps.append(q)
        if n > 1 and n not in ps: ps.append(n)
    for q in ps:
        r = q**(-(1+w_arr))
        out += math.log(q)**2*r/(1-r)
    return out

def D_N_grid(w_arr, N=None):
    """D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w},  Re w > 0 (analytic continuation).
       D(w) = sum_m c_m Psi(m(1+w)),  c_m = sum_{l|m} mu(l) l;  p|N terms removed."""
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w_arr)
    for m in range(1, len(C_COEFF)+1):
        c = C_COEFF[m-1]
        if c == 0: continue
        sv = m*(1+w_arr)
        if m == 1:
            out += c*np.array([_Psi_mp(mp.mpc(zz)) for zz in sv])
        else:
            out += c*_Psi_series(sv)
    return out - _rm_small_primes(w_arr, N)

def D_N(w, N=None):
    return complex(D_N_grid(np.array([complex(w)]), N)[0])

def K_N_beta(s, z, SN, N):
    w = s+z
    Km = (Gamma(0.5-s)*Gamma(w)/Gamma(0.5+z)
          + Gamma(0.5-z)*Gamma(w)/Gamma(0.5+s)
          - Gamma(0.5-s)*Gamma(0.5-z)/Gamma(1-s-z))
    return N**(-w)*SN*zeta_c(w)*P_N(w, N)*Km

def K_N_fact(s, z, SN, N):
    w = s+z
    X1 = lambda u: Gamma((1.5-u)/2)/Gamma((1.5+u)/2)
    return SN*(math.pi/N)**w*P_N(w, N)*zeta_c(1-w)*X1(s)*X1(z)

def gram_P(p, ts, sigmas):
    CHI, js = char_table(p); nch = len(js)
    pts = [complex(sg, t) for sg in sigmas for t in ts]
    A = np.zeros((nch, len(pts)), dtype=np.complex128)
    for i, s in enumerate(pts):
        A[:, i] = g_chi(s, p, CHI)/(1+s)
    return A

def normP(p, alpha, beta=0.125, T=15.0, dt=0.0125):
    ts = np.arange(-T, T+1e-9, dt)
    A = gram_P(p, ts, (alpha, beta))
    G = (A*dt) @ A.conj().T
    ev = np.linalg.eigvalsh(G)[::-1].real
    phi = p-1
    return dict(normP=float(2.0/phi*ev[0]), trP=float(2.0/phi*ev.sum()),
                effrank=float(ev.sum()**2/(ev**2).sum()))

def selftest():
    ok = True
    def chk(name, val, tol):
        nonlocal ok
        good = val < tol; ok = ok and good
        print(f"  [{'PASS' if good else 'FAIL'}] {name}: {val:.3e} (tol {tol:.0e})")
    print("== ll_core self test ==")
    errs = []
    for s in [0.6+3.1j, 1.1+0j, 0.55-12j]:
        av = np.array([1/97, 5/97, 0.7]); z = hurwitz(s, av)
        for i, a in enumerate(av):
            errs.append(abs(z[i]-complex(mp.zeta(mp.mpc(s), mp.mpf(a)))))
    chk("hurwitz vs mpmath", max(errs), 1e-10)
    p = 97; CHI, js = char_table(p)
    P = primes_upto(200000); Pk = P[P != p]
    s = 2.0+1.7j; av = np.arange(1, p)/p
    L = (p**(-s))*(CHI @ hurwitz(s, av))
    chip = CHI[:, (Pk % p)-1]
    fac = 1.0/(1.0-chip*(Pk.astype(float)**(-s))[None, :])
    Lprod = np.exp(np.sum(np.log(fac), axis=1))
    chk("L(s,chi) vs Euler product", float(np.max(np.abs(L-Lprod)/np.abs(L))), 1e-7)
    N = 2*p; SN = S_ser(N)
    s = 1.0+0.3j; z = 1.0-0.15j
    chk("(2.11) vs (2.12) at w=2", abs(K_N_beta(s,z,SN,N)-K_N_fact(s,z,SN,N))/abs(K_N_fact(s,z,SN,N)), 1e-6)
    PR = primes_upto(2_000_000); PRo = PR[PR > 2]; LP2 = np.log(PRo.astype(float))**2
    w = 2.0; r = PRo.astype(float)**(-(1+w))
    direct = float(np.sum(LP2*r/(1-r)))          # p>2 only: matches (n,N)=1 for even N
    direct -= math.log(97.0)**2*97.0**(-(1+w))/(1-97.0**(-(1+w)))   # p=97 | N=194
    chk("D_N(2) vs direct", abs(D_N(2.0,N).real-direct)/direct, 2e-3)
    d = D_N(0.08, N).real; k = K_N_beta(0.04,0.04,SN,N).real
    print(f"  [info] D_N(0.08)={d:.4f}  [1/(4a^2)={1/(4*0.04**2):.4f}]")
    print(f"  [info] K_N(0.04,0.04)={k:.4f}  [K+1/(4a^2)={k+1/(4*0.04**2):.4f}]")
    print("== " + ("ALL PASS" if ok else "SOME FAILED") + " ==")
    return ok

if __name__ == "__main__":
    selftest()
