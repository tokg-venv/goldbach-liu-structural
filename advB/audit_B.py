"""advB/audit_B.py -- EXACT-RATIONAL recomputation of the arithmetic Lambda-sum
of rig1 Theorem 6.1 (eq. 6.1), for the explicit rig2/h7 pair (N=14002, bg=400.1).

A = (1/N) sum_{(m,N)=1} Lambda(m) f(m/N) [ sum_l Lambda(m+lN) g((m+lN)/N)
                                         - sum_l Lambda(lN-m) g((lN-m)/N) ]
with f(u)=b(Nu), g(u)=sqrt(u)*psi(u), b,psi P1 with node data from the npz.
All interpolation weights t are computed as EXACT Fractions from the binary floats;
all coefficients c_m*psi(n/N) are accumulated EXACTLY as Fractions in
    A = N^{-3/2} * sum_{(p,q,n)} Q_{p,q,n} * log(p)*log(q)*sqrt(n).
Only the final transcendental evaluation is floating point (mpmath 60 dps).
"""
import numpy as np, math, sys, json
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 60

z = np.load('rig2/data/pair_bg400.npz')
N = int(z['N']); bgnod = float(z['bg']); bn=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
bg = float(un[-1])            # exact support upper end = last node value (float)
ag = float(un[0])
print('N',N,'bg(node)=',repr(bg),'ag=',repr(ag),'nb',len(bn),'ng',len(un))

# ---- node index for integer m (all integers 1..1399 are b nodes) ----
node_of_int = {}
for i,x in enumerate(bn):
    xf=float(x)
    if xf == int(xf) and 0 <= int(xf) <= 2000:
        node_of_int[int(xf)] = i
print('int nodes found:', len(node_of_int), 'min',min(node_of_int),'max',max(node_of_int), 'all 1..1399?',
      all(m in node_of_int for m in range(1,1400)))
assert all(m in node_of_int for m in range(2,1400))

# ---- primes up to 3000 (trial division only) ----
small=[]
for n in range(2,3001):
    if all(n%p for p in small if p*p<=n): small.append(n)
print('small primes', len(small))

def prime_base(n):
    """return p if n=p^k, else None. Independent trial division."""
    x=n
    for p in small:
        if p*p>x: break
        if x%p==0:
            while x%p==0: x//=p
            return p if x==1 else None
    return x if x>1 else None   # n itself prime (no divisor <= sqrt(n))

# ---- exact P1 interpolation of psi at u=n/N ----
un_num = {}  # lazy cache: index -> (num,den)
def node_frac(j):
    v = un_num.get(j)
    if v is None:
        v = float(un[j]).as_integer_ratio(); un_num[j]=v
    return v

def elem_exact(n):
    """find j with un[j] <= n/N < un[j+1]; exact. returns j, t=Fraction"""
    u = float(n)/N
    j = int(np.searchsorted(un, u, 'right')) - 1
    j = max(0, min(j, len(un)-2))
    # exact adjustment:  lt(j): n/N < un[j] ;  ge(j): n/N >= un[j]
    def lt(j):
        p,q = node_frac(j); return n*q < p*N
    def ge(j):
        p,q = node_frac(j); return n*q >= p*N
    while j > 0 and lt(j): j -= 1
    while j < len(un)-2 and ge(j+1): j += 1
    p0,q0 = node_frac(j); p1,q1 = node_frac(j+1)
    x0 = Fraction(p0,q0); x1 = Fraction(p1,q1)
    t = (Fraction(n,N) - x0) / (x1 - x0)
    return j, t

def psi_frac(j,t):
    dj = Fraction(*float(d[j]).as_integer_ratio())
    dj1= Fraction(*float(d[j+1]).as_integer_ratio())
    return dj*(1-t) + dj1*t

# ---- build exact coefficients ----
Q = {}         # (p_m, p_n, n) -> Fraction
nterm = 0; mcount = 0
Lmax = int(math.floor(bg))+2
bg_frac = Fraction(*bg.as_integer_ratio())
for m in range(2, 1400):
    if math.gcd(m,N)!=1: continue
    pm = prime_base(m)
    if pm is None: continue
    i = node_of_int[m]
    cm = Fraction(*float(c[i]).as_integer_ratio())
    if cm == 0: continue
    mcount += 1
    for sgn in (+1,-1):
        ell = 0
        while True:
            ell += 1
            if ell > Lmax+2: break
            n = m + ell*N if sgn>0 else ell*N - m
            if n <= 0: continue
            if Fraction(n,1)/N >= bg_frac: break
            pn = prime_base(n)
            if pn is None: continue
            j,t = elem_exact(n)
            if t < 0 or t > 1:
                print('OUT OF RANGE', n, float(t)); sys.exit(1)
            ps = psi_frac(j,t)
            q = (cm*ps) if sgn>0 else -(cm*ps)
            key=(pm,pn,n)
            Q[key] = Q.get(key,Fraction(0)) + q
            nterm += 1
print('terms:',nterm,'m count:',mcount,'distinct keys:',len(Q))

# ---- exact rational accumulation then mp evaluation ----
Nmp = mp.mpf(N)
fac = Nmp**mp.mpf(-1.5)   # 1/(N sqrt N)
prec_logs = {}
def lg(p):
    v = prec_logs.get(p)
    if v is None: v = mp.log(mp.mpf(p)); prec_logs[p]=v
    return v
sq = {}
def rsq(n):
    v=sq.get(n)
    if v is None: v=mp.sqrt(mp.mpf(n)); sq[n]=v
    return v
tot = mp.mpf(0)
sumabs = mp.mpf(0)
for (pm,pn,n),qq in Q.items():
    coef = mp.mpf(qq.numerator)/mp.mpf(qq.denominator)
    term = coef*lg(pm)*lg(pn)*rsq(n)
    tot += term
    sumabs += abs(term)
A = tot*fac
print('sum |terms| (before 1/N factors):', mp.nstr(sumabs,12))
print('EXACT-rational arithmetic Lambda sum A =', mp.nstr(A,30))
print('  as float:', repr(float(A)))
print('  rig2 reported      Arith = 0.29558913106258256')
print('  h7 float           Arith = 0.29558913106258256')

# ---- second pass: plain float64 accumulation of the SAME exact terms ----
fsumv=[]
import math as mth
for (pm,pn,n),qq in Q.items():
    coef = qq.numerator/qq.denominator
    fsumv.append(coef*mth.log(pm)*mth.log(pn)*mth.sqrt(n))
Afloat = mth.fsum(fsumv)*N**(-1.5)
print('float64 re-evaluation of same terms:', repr(Afloat), ' diff to mp:', float(A)-Afloat)

json.dump(dict(N=N,bg=bg,nterms=nterm,mcount=mcount,nkeys=len(Q),
   A=mp.nstr(A,40), Afloat=Afloat, sumabs=mp.nstr(sumabs,20)),
   open('advB/B_result.json','w'), indent=1)
print('saved advB/B_result.json')
