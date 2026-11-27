"""s/d/sum_version.py -- task-39: the SUM version of the Hexagon identity.

Exact identity (derived in s/d/report.md, general g, same reasoning as r/rw/a Thm 4.7):
  <T_N v_g, v_f> = (1/N) sum_m Lambda(m) b(m) [ g(1+m/N) Lambda(N+m)
                                                 - g(1-m/N) Lambda(N-m) ]
                   - S(N) * J(1),
  J(1) = Int_0^inf f(u)[g(1+u) - g(1-u)] du ,  f(u) = b(Nu).

SPECIAL CASE (antisymmetric g about 1, g(1+y) = -g(1-y), g=+1 on the support of f):
  <T_N v_g, v_f> = C_N(b)/N - 2 S(N) Int b / N,
  C_N(b) = sum_{(m,N)=1} Lambda(m) b(m) [Lambda(N-m) + Lambda(N+m)].

This script:
  (1) computes the norm factors ||v_f||, ||v_g|| from Hexagon (2);
  (2) computes C_N(b), S(N), J(1) exactly;
  (3) computes the certified lower bound  ||T_N|| >= |RHS|/(||v_f|| ||v_g||);
  (4) checks model-vs-arithmetic: C_N vs 2 S(N) Int b  (the model is the MEAN).
"""
import numpy as np, math, json, sys
from scipy.integrate import quad

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423

# ---------------- sieve of Lambda ----------------
def sieve_lambda(n):
    lam = np.zeros(n+1)
    spf = np.zeros(n+1, dtype=np.int64); primes = []
    for i in range(2, n+1):
        if spf[i] == 0:
            spf[i] = i; primes.append(i)
        for p in primes:
            ip = i*p
            if ip > n or p > spf[i]: break
            spf[ip] = p
    for p in primes:
        pk = p
        while pk <= n:
            lam[pk] = math.log(p); pk *= p
    return lam

def singular_series(N):
    res = 2*C2; n = N; d = 2
    while d*d <= n:
        if n % d == 0:
            while n % d == 0: n //= d
            if d > 2: res *= (d-1)/(d-2)
        d += 1 if d == 2 else 2
    if n > 2: res *= (n-1)/(n-2)
    return res

# ---------------- C^inf bump b on [a1,a2] (m-units), peak 1 ----------------
def bump(m, a1, a2):
    m = np.asarray(m, dtype=float); out = np.zeros_like(m)
    W = a2-a1
    nz = (m > a1) & (m < a2)
    if np.any(nz):
        x = (m[nz]-a1)/W
        out[nz] = np.exp(4.0 - 1.0/(x*(1.0-x)))
    return out
def bumpd(m, a1, a2):
    m = np.asarray(m, dtype=float); out = np.zeros_like(m)
    W = a2-a1
    nz = (m > a1) & (m < a2)
    if np.any(nz):
        x = (m[nz]-a1)/W
        out[nz] = bump(m[nz], a1, a2)*((1.0-2*x)/(x*x*(1.0-x)**2))/W
    return out

# ---------------- antisymmetric g about u=1 ----------------
class GAnti:
    """g(u) = -1 on (4/5+eps, 1-y0), +1 on (1+y0, 6/5-eps), smooth odd ramp of half-width y0
       around 1, smooth ramps to 0 near 4/5 and 6/5 (width OUT)."""
    def __init__(self, y0, OUT=0.1):
        self.y0 = y0; self.OUT = OUT
    @staticmethod
    def _S(x):   # 0->1 on [0,1], C^inf
        x = np.asarray(x, float); out = np.zeros_like(x)
        nz = (x > 0) & (x < 1)
        out[nz] = np.exp(-1.0/(x[nz]*(1-x[nz])))/math.exp(-4.0)
        return out
    @staticmethod
    def _Sd(x):
        x = np.asarray(x, float); out = np.zeros_like(x)
        nz = (x > 0) & (x < 1)
        out[nz] = np.exp(-1.0/(x[nz]*(1-x[nz])))*((1-2*x[nz])/(x[nz]**2*(1-x[nz])**2))/math.exp(-4.0)
        return out
    def gd(self, u):
        u = np.asarray(u, float); g = np.zeros_like(u); d = np.zeros_like(u)
        y0 = self.y0; OUT = self.OUT
        # left outer ramp: 0 -> -1 on [4/5, 4/5+OUT]
        m = (u > 0.8) & (u < 0.8+OUT)
        if np.any(m):
            x = (u[m]-0.8)/OUT; g[m] = -self._S(x); d[m] = -self._Sd(x)/OUT
        # plateau -1 on [0.8+OUT, 1-y0]
        m = (u >= 0.8+OUT) & (u <= 1-y0); g[m] = -1.0
        # inner odd ramp -1 -> +1 on [1-y0, 1+y0]; g = -1 + 2 S(t)
        m = (u > 1-y0) & (u < 1+y0)
        if np.any(m):
            x = (u[m]-(1-y0))/(2*y0); g[m] = -1.0 + 2*self._S(x); d[m] = 2*self._Sd(x)/(2*y0)
        # plateau +1
        m = (u >= 1+y0) & (u <= 1.1); g[m] = 1.0
        # right outer ramp +1 -> 0 on [1.1, 1.2]
        m = (u > 1.1) & (u < 1.2)
        if np.any(m):
            x = (u[m]-1.1)/OUT; g[m] = 1.0 - self._S(x); d[m] = -self._Sd(x)/OUT
        return g, d
    def g(self,u): return self.gd(u)[0]
    def dg(self,u): return self.gd(u)[1]

def norm2_vf(N, a1, a2, alpha, beta):
    """||v_f||^2 = (1/2pi N) Int v^{2a} |b/2 - v b'|^2 / (1+v^{-2Delta}) dv."""
    D = beta-alpha
    f = lambda v: v**(2*alpha)*(bump(v,a1,a2)/2 - v*bumpd(v,a1,a2))**2/(1+v**(-2*D))
    val,_ = quad(f, a1, a2, limit=400, epsabs=1e-15, epsrel=1e-12)
    return val/(2*math.pi*N)

def norm2_vg(N, G, alpha, beta):
    D = beta-alpha
    f = lambda u: (N*u)**(2*alpha)*(G.g(u)/2 - u*G.dg(u))**2/(1+(N*u)**(-2*D))
    val,_ = quad(f, 0.8, 1.2, limit=800, points=[1.1,1.2,0.8,0.9], epsabs=1e-15, epsrel=1e-12)
    return val/(2*math.pi)

def J1(N, a1, a2, G):
    """J(1) = (1/N) Int b(w)[g(1+w/N)-g(1-w/N)] dw."""
    f = lambda w: bump(w,a1,a2)*(G.g(1+w/N)-G.g(1-w/N))/N
    val,_ = quad(f, a1, a2, limit=400, epsabs=1e-16, epsrel=1e-13)
    return val

def run(N, a1, a2, lam=None, verbose=True):
    alpha = 1.0/math.log(N); beta = 0.125; D = beta-alpha
    assert a2 < N/10.0 and alpha < 1/9.0
    if lam is None: lam = sieve_lambda(3*N)
    # b support [a1,a2]; ensure coprimality test
    ms = np.arange(int(math.floor(a1))+1, int(math.ceil(a2)))
    bv = bump(ms, a1, a2)
    keep = bv > 1e-14
    ms = ms[keep]; bv = bv[keep]
    cop = np.array([math.gcd(int(m), N) == 1 for m in ms])
    ms = ms[cop]; bv = bv[cop]
    Csum = float(np.sum(lam[ms]*bv*(lam[N-ms] + lam[N+ms])))
    intb,_ = quad(lambda w: bump(w,a1,a2), a1, a2, limit=400, epsabs=1e-16, epsrel=1e-13)
    S = singular_series(N)
    y0 = 0.9*a1/N
    G = GAnti(y0, OUT=0.1)
    J = J1(N, a1, a2, G)
    nf2 = norm2_vf(N, a1, a2, alpha, beta)
    ng2 = norm2_vg(N, G, alpha, beta)
    RHS = Csum/N - S*J
    model = S*J                # model main term (Theta_K)
    arith = Csum/N             # arithmetic term (Theta_P)
    R = abs(RHS)/math.sqrt(nf2*ng2)
    main_ratio = abs(model)/math.sqrt(nf2*ng2)
    out = dict(N=N, a1=a1, a2=a2, alpha=alpha, S=S, intb=intb, C_N=Csum,
               model=model, arith=arith, J1=J, J1_expect=2*intb/N,
               nvf=math.sqrt(nf2), nvg=math.sqrt(ng2),
               RHS=RHS, R=R, main_ratio=main_ratio,
               ratio_C_over_model=Csum/(S*N*J) if J>0 else None,
               model_over_mean=Csum/(2*S*intb) if intb>0 else None,
               y0=y0)
    if verbose:
        print(json.dumps({k:(round(v,10) if isinstance(v,float) else v) for k,v in out.items()}))
    return out

if __name__ == "__main__":
    Ns = [int(x) for x in sys.argv[1:]] or [22054, 30030]
    for N in Ns:
        lam = sieve_lambda(3*N)
        # scan geometries: a2 = N/10 - margin ; width fraction
        rows=[]
        for frac in [0.05,0.1,0.2,0.33,0.5,0.67,0.8]:
            a2 = N/10.0 - 1
            a1 = a2*(1-frac)
            if a1 < 3: continue
            o = run(N, a1, a2, lam=lam, verbose=False)
            rows.append(o)
        rows.sort(key=lambda r: -r['R'])
        print(f"=== N={N}  S(N)={rows[0]['S']:.4f}  alpha={rows[0]['alpha']:.5f}")
        print(f"{'a1':>8} {'a2':>8} {'C_N':>10} {'2S*intb':>10} {'arith':>9} {'model':>9} {'RHS':>9} {'R':>8} {'mainR':>8} {'C/mean':>7}")
        for r in rows:
            print(f"{r['a1']:8.1f} {r['a2']:8.1f} {r['C_N']:10.3f} {2*r['S']*r['intb']:10.3f} "
                  f"{r['arith']:9.4f} {r['model']:9.4f} {r['RHS']:9.4f} {r['R']:8.4f} {r['main_ratio']:8.4f} "
                  f"{r['C_N']/(2*r['S']*r['intb']):7.3f}")
