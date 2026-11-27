"""n0/audit_B_n0.py -- EXACT-RATIONAL independent recomputation of the arithmetic
Lambda-sum of rig1 Theorem 6.1 (eq. 6.1) for the n0 pair (N=90014, bg=60.1).
Independent of rig2/lib_rig.py: Fractions everywhere, trial-division primality,
mpmath 60 dps only in the final evaluation.
"""
import numpy as np, math, sys, json
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 60

PAIR = sys.argv[1] if len(sys.argv)>1 else 'n0/pair_90014_bg60p1.npz'
z = np.load(PAIR)
N = int(z['N']); bn=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
bg = float(un[-1])            # exact support upper end = last node value (float)
ag = float(un[0])
Rmax = int(round(float(bn[-1])))
print('N',N,'bg(node)=',repr(bg),'ag=',repr(ag),'nb',len(bn),'ng',len(un),'Rmax',Rmax, flush=True)

node_of_int = {}
for i,x in enumerate(bn):
    xf=float(x)
    if xf == int(xf) and 0 <= int(xf) <= Rmax+2:
        node_of_int[int(xf)] = i
print('int nodes found:', len(node_of_int), 'min',min(node_of_int),'max',max(node_of_int),
      'all 2..Rmax?', all(m in node_of_int for m in range(2,Rmax+1)), flush=True)
assert all(m in node_of_int for m in range(2,Rmax+1))

# primes up to 4000 by trial division (need sqrt(max n) ~ sqrt(bg*N) = 2325)
small=[]
for n in range(2,4001):
    if all(n%p for p in small if p*p<=n): small.append(n)
print('small primes', len(small), flush=True)

def prime_base(n):
    x=n
    for p in small:
        if p*p>x: break
        if x%p==0:
            while x%p==0: x//=p
            return p if x==1 else None
    return x if x>1 else None

un_num = {}
def node_frac(j):
    v = un_num.get(j)
    if v is None:
        v = float(un[j]).as_integer_ratio(); un_num[j]=v
    return v

def elem_exact(n):
    u = float(n)/N
    j = int(np.searchsorted(un, u, 'right')) - 1
    j = max(0, min(j, len(un)-2))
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

Qd = {}
nterm = 0; mcount = 0
Lmax = int(math.floor(bg))+2
bg_frac = Fraction(*bg.as_integer_ratio())
for m in range(2, Rmax+1):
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
            Qd[key] = Qd.get(key,Fraction(0)) + q
            nterm += 1
print('terms:',nterm,'m count:',mcount,'distinct keys:',len(Qd), flush=True)

Nmp = mp.mpf(N); fac = Nmp**mp.mpf(-1.5)
prec_logs = {}; sq = {}
def lg(p):
    v = prec_logs.get(p)
    if v is None: v = mp.log(mp.mpf(p)); prec_logs[p]=v
    return v
def rsq(n):
    v=sq.get(n)
    if v is None: v=mp.sqrt(mp.mpf(n)); sq[n]=v
    return v
tot = mp.mpf(0); sumabs = mp.mpf(0)
for (pm,pn,n),qq in Qd.items():
    coef = mp.mpf(qq.numerator)/mp.mpf(qq.denominator)
    term = coef*lg(pm)*lg(pn)*rsq(n)
    tot += term; sumabs += abs(term)
A = tot*fac
print('sum |terms| (before 1/N factors):', mp.nstr(sumabs,12), flush=True)
print('EXACT-rational arithmetic Lambda sum A =', mp.nstr(A,40), flush=True)
print('  as float:', repr(float(A)), flush=True)
import math as mth
fsumv=[]
for (pm,pn,n),qq in Qd.items():
    fsumv.append((qq.numerator/qq.denominator)*mth.log(pm)*mth.log(pn)*mth.sqrt(n))
Afloat = mth.fsum(fsumv)*N**(-1.5)
print('float64 re-evaluation of same terms:', repr(Afloat), ' diff to mp:', float(A)-Afloat, flush=True)
json.dump(dict(N=N,bg=bg,nterms=nterm,mcount=mcount,nkeys=len(Qd),
   A=mp.nstr(A,40), Afloat=Afloat, sumabs=mp.nstr(sumabs,20)),
   open('n0/audit_B_result.json','w'), indent=1)
print('saved n0/audit_B_result.json', flush=True)
