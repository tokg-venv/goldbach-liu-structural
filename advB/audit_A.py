"""advB/audit_A.py -- independent delta_N and norms (different method from rig2).
delta_N: C_2 via Euler product p<=1e7 (float64 fsum) + explicit tail bound
norm_f: mpmath 60 dps, per-element Gauss-Legendre(40) in local substitution m=m0(1+w)
norm_g: exact-element integral via substitution + GL(8) in w (vectorised float64),
        plus mpmath check on random subset.
"""
import numpy as np, math, mpmath as mp, json, sys

mp.mp.dps = 60
z = np.load('rig2/data/pair_bg400.npz')
N = int(z['N']); bg=float(z['bg']); bn=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
print('N',N,'bg',bg,'nb',len(bn),'ng',len(un))
lg = mp.log(N)
al = 1/lg; be = mp.mpf(1)/8; Dl = be-al
print('alpha',mp.nstr(al,25)); print('Delta',mp.nstr(Dl,25))

# ---------- delta_N: independent C_2 ----------
Pmax = 10**7
bs = np.ones(Pmax+1, dtype=bool); bs[:2]=False
for i in range(2,int(Pmax**0.5)+1):
    if bs[i]: bs[i*i::i]=False
pr = np.nonzero(bs)[0]; pr = pr[pr>2]
print('primes <= Pmax:', len(pr))
x = 1.0/(pr.astype(np.float64)-1.0)**2
logs = np.log1p(-x)
L = math.fsum(logs.tolist())
tail = 1.0/Pmax + 1.0/(Pmax*Pmax)     # sum_{n>Pmax} 1/n^2 upper bound; x^2 tail negligible
tail2 = (1.0/Pmax**3 + 1.0/Pmax**4)
Clo = mp.e**(mp.mpf(L - tail - tail2))
Chi = mp.e**(mp.mpf(L + 1e-15))       # fsum rounding ~1e-16
print('C2 =',mp.nstr(Clo,22),' .. ',mp.nstr(Chi,22),' width',mp.nstr(Chi-Clo,5))
# factor N
def factor(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
fac = factor(N); print('factors',fac)
rat = mp.mpf(1)
for p in fac:
    if p>2: rat *= mp.mpf(p-1)/mp.mpf(p-2)
S_lo = 2*Clo*rat; S_hi = 2*Chi*rat
delta_lo = mp.sqrt(S_lo/N)*lg**mp.mpf('1.5')
delta_hi = mp.sqrt(S_hi/N)*lg**mp.mpf('1.5')
print('S(N) =',mp.nstr(S_lo,20),' .. ',mp.nstr(S_hi,20))
print('delta_N =',mp.nstr(delta_lo,20),' .. ',mp.nstr(delta_hi,20),' width',mp.nstr(delta_hi-delta_lo,5))
# unit check on 30030
N2=30030; r2=mp.mpf(1)
for p in factor(N2):
    if p>2: r2*=mp.mpf(p-1)/mp.mpf(p-2)
d2 = mp.sqrt(2*Chi*r2/N2)*mp.log(N2)**mp.mpf('1.5')
print('delta_N(30030) (upper) =',mp.nstr(d2,20),'   reference 0.4323102395875476')

# ---------- norm_f: (1/2piN) int kappa(m)(f/2-m f')^2 dm ----------
p2 = 2*al; q2 = 2*Dl
moments = []
xg, wg = np.polynomial.legendre.leggauss(40)
xg = mp.matrix([mp.mpf(float(t)) for t in (xg+1)/2]).T  # as list
tgl = [mp.mpf(float((x+1)/2)) for x in np.polynomial.legendre.leggauss(40)[0]]
wgl = [mp.mpf(float(w/2))      for w in np.polynomial.legendre.leggauss(40)[1]]
def elem_integral(m0, m1, A, B):
    h = m1-m0; delta = h/m0
    # int_{m0}^{m1} kappa(m)(A+B m)^2 dm ; m=m0(1+w), dm=m0 dw
    tot = mp.mpf(0)
    for t,wt in zip(tgl,wgl):
        w = delta*t
        m = m0*(1+w)
        kap = m**p2/(1+m**(-q2))
        Lv = A + B*m
        tot += wt*kap*Lv*Lv
    return m0*delta*tot
NF = mp.mpf(0)
nm = len(bn)-1
for e in range(nm):
    m0 = mp.mpf(float(bn[e])); m1 = mp.mpf(float(bn[e+1]))
    h = m1-m0
    ce = mp.mpf(float(c[e])); ce1 = mp.mpf(float(c[e+1]))
    s = (ce1-ce)/h
    A = (ce - s*m0)/2; B = -s/2
    NF += elem_integral(m0,m1,A,B)
NF = NF/(2*mp.pi*N)
print('||v_f||^2 =',mp.nstr(NF,20))
# convergence check: GL 20 vs 40 vs 80
for ngl in [20,40,80]:
    tt=[mp.mpf(float((x+1)/2)) for x in np.polynomial.legendre.leggauss(ngl)[0]]
    ww=[mp.mpf(float(w/2))      for w in np.polynomial.legendre.leggauss(ngl)[1]]
    tot=mp.mpf(0)
    for e in range(nm):
        m0=mp.mpf(float(bn[e])); m1=mp.mpf(float(bn[e+1])); h=m1-m0
        ce=mp.mpf(float(c[e])); ce1=mp.mpf(float(c[e+1])); s=(ce1-ce)/h
        A=(ce-s*m0)/2; B=-s/2; delta=h/m0
        sub=mp.mpf(0)
        for t,wt in zip(tt,ww):
            m=m0*(1+delta*t); kap=m**p2/(1+m**(-q2)); Lv=A+B*m
            sub+=wt*kap*Lv*Lv
        tot+=m0*delta*sub
    print('  GL',ngl,':',mp.nstr(tot/(2*mp.pi*N),22))

# ---------- norm_g: (1/2pi) sum_e (Delta psi /h)^2 int_e W du ----------
alf = float(al); Dlf = float(Dl)
p = 2*alf; q = 2*Dlf
u = un; h = np.diff(u); dd = np.diff(d)
u1 = u[:-1]; delta = h/u1
# int_e W du = N^{1/4} u1^{17/4} * int_0^delta (1+w)^{13/4}/(1+(N u1)^{2Dl}(1+w)^{2Dl}) dw
def elem_W_int(u1, delta, ngl=8):
    xg,wg = np.polynomial.legendre.leggauss(ngl)
    xg=(xg+1)/2; wg=wg/2
    c1 = (N*u1)**(2*Dlf)
    tot = np.zeros_like(u1)
    for t,wt in zip(xg,wg):
        w = delta*t
        tot += wt*(1+w)**(13.0/4)/(1+c1*(1+w)**(2*Dlf))
    return (N**0.25)*(u1**(17.0/4))*delta*tot
IW = np.zeros(len(u1))
for ngl in [2,4,8]:
    IWngl = elem_W_int(u1, delta, ngl)
    print('  norm_g GL',ngl,':',(1/(2*mp.pi))*math.fsum(((dd/h)**2*IWngl).tolist()) if ngl==2 else '')
# use GL8
IW = elem_W_int(u1,delta,8)
NG = (1.0/(2*math.pi))*math.fsum(((dd/h)**2*IW).tolist())
print('||v_g||^2 =',repr(NG))
# mpmath spot check of element integrals
rng=np.random.default_rng(7); ids=rng.choice(len(u1),size=300,replace=False)
mx=0
for i in ids:
    a0=mp.mpf(float(u1[i])); dd_=mp.mpf(float(delta[i]))
    f=lambda w: (1+w)**mp.mpf(13)/4 if False else (1+w)**(mp.mpf(13)/4)/(1+(N*a0)**(2*Dl)*(1+w)**(2*Dl))
    ref = mp.quad(f,[0,mp.mpf(float(dd_))])
    ref = (N**mp.mpf(1)/4 if False else mp.mpf(N)**(mp.mpf(1)/4))*a0**(mp.mpf(17)/4)*ref
    err=abs((mp.mpf(float(IW[i]))-ref)/ref)
    mx=max(mx,float(err))
print('max rel diff GL8 vs mp.quad on 300 elements:',mx)
json.dump(dict(C2=[mp.nstr(Clo,25),mp.nstr(Chi,25)],S=[mp.nstr(S_lo,25),mp.nstr(S_hi,25)],
               delta=[mp.nstr(delta_lo,25),mp.nstr(delta_hi,25)],
               delta30030=mp.nstr(d2,25), nf2=mp.nstr(NF,25), ng2=repr(NG)),
          open('advB/A_result.json','w'), indent=1)
