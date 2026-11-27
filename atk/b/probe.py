# atk/b/probe.py -- diagnostic numerics for task-24: h_chi = g_chi/(1+s), D/K/P structure.
# Uses rig/s3/op.npz (paper caliber: g_imprim, N=194, alpha=0.06, T=10, dt=0.03)
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import ll_core as lc

OUT = os.path.join(ROOT,'atk','b')
os.makedirs(OUT, exist_ok=True)
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT, MP, MD, MK, A = Z['MT'], Z['MP'], Z['MD'], Z['MK'], Z['A']
ts = Z['ts']; dt=float(Z['dt']); alpha=float(Z['alpha']); beta=0.125
n = MT.shape[0]; M=len(ts)
CHI, js = lc.char_table(97)
phi = 96.0

c = 32                    # row index of the best character (label js[32]=65; report calls it chi=32)
h = A[c]
nv = float(np.vdot(h,h).real)
def ray(v):
    q=float(np.vdot(v,v).real)
    return dict(R=float(np.vdot(v,MT@v).real/q), P=float(np.vdot(v,MP@v).real/q),
                D=float(np.vdot(v,MD@v).real/q), K=float(np.vdot(v,MK@v).real/q), nv=q)
r32 = ray(h)
print('h_chi(32):', json.dumps({k:round(v,6) for k,v in r32.items()}), flush=True)

# ---------- 1. Gram matrix G = dt * A A^H ; P = (2/phi) ||G e_c||^2 / G_cc
G = dt*(A @ A.conj().T)
Gc = G[:,c]; Gcc = G[c,c]
sum2 = float(np.sum(np.abs(Gc)**2))
print('Gcc = %.6f  ||Ge_c||^2 = %.6f  ratio = %.6f'%(Gcc.real, sum2, sum2/Gcc.real**2), flush=True)
print('P(norm) = (2/phi)*ratio*Gcc = %.6f  (check %.6f)'%((2/phi)*sum2/Gcc.real, r32['P']), flush=True)
print('single-term bound (2/phi)Gcc = %.6f'%((2/phi)*Gcc.real), flush=True)
ordw = np.argsort(-np.abs(Gc))
print('top off-diagonal rows for chi row32:')
for k in ordw[:8]:
    print('   row=%2d |G|=%.5f  Gcc=%.4f rel=%.4f phase=%.3f'%(k, abs(Gc[k]), abs(Gcc), abs(Gc[k])/abs(Gcc), np.angle(Gc[k]/Gcc)), flush=True)
cum = np.cumsum(np.abs(Gc[ordw])**2)/sum2
print('cumulative energy shares 1,2,3,5,10,48:', [round(float(cum[i]),4) for i in (0,1,2,4,9,47)], flush=True)

# ---------- 2. D: positive series via H(n), n <= Nmax
NMAX = 100000
sieve = np.ones(NMAX+1, dtype=bool); sieve[:2]=False
for p in range(2,int(NMAX**0.5)+1):
    if sieve[p]: sieve[p*p::p]=False
primes = np.nonzero(sieve)[0]
Lam = np.zeros(NMAX+1)
for p in primes:
    lp = math.log(p); pk=p
    while pk<=NMAX:
        Lam[pk]=lp; pk*=p
np.save(os.path.join(OUT,'Lam.npy'), Lam)
ns = np.arange(2,NMAX+1)
keep = (ns % 2 != 0) & (ns % 97 != 0)       # (n,N)=1, N=194
ns = ns[keep]; lam = Lam[ns]
logn = np.log(ns.astype(float))
# weights for H(n): on each line: dt * n^{-s_i} * conj(h_i)/(1+s_i)
s = np.concatenate([alpha+1j*ts, beta+1j*ts])
w = np.concatenate([dt*np.conj(h[:M])/(1+s[:M]), dt*np.conj(h[M:])/(1+s[M:])])
w = np.conj(w)   # H(n) = sum_i n^{-s_i} * conj(h_i) * dt/(1+s_i) = sum_i exp(-s_i logn) * w_i with w_i=dt*conj(h_i)/(1+s_i)
w = np.concatenate([dt*np.conj(h[:M])/(1+s[:M]), dt*np.conj(h[M:])/(1+s[M:])])
Hvals = np.empty(len(ns), dtype=np.complex128)
CH = 4000
for i0 in range(0,len(ns),CH):
    nn = ns[i0:i0+CH]; T = np.log(nn.astype(float))
    E = np.exp(-1j*np.outer(T, ts))          # (chunk, M) : n^{-it}
    Ha = (E * (dt*np.conj(h[:M])/(1+alpha+1j*ts))[None,:]).sum(1) * nn.astype(float)**(-alpha)
    Hb = (E * (dt*np.conj(h[M:])/(1+beta+1j*ts))[None,:]).sum(1) * nn.astype(float)**(-beta)
    Hvals[i0:i0+CH] = Ha+Hb
Dser = np.cumsum(lam**2/ns.astype(float)*np.abs(Hvals)**2)
Dt = Dser[-1]/nv     # normalized by ||h||_L2^2 = nv*dt ... careful
print('D series total (raw) = %.6f ; normalized (raw/nv) = %.6f ; MD gives D = %.6f'%(Dser[-1], Dser[-1]/nv, r32['D']), flush=True)
for N0 in (1000,3000,10000,30000,100000):
    j = np.searchsorted(ns,N0)
    print('   D_series(n<=%6d) = %.6f   (normalized %.6f)'%(N0, Dser[j-1], Dser[j-1]/nv), flush=True)
# decay of |H(n)|
print('|H(n)| for selected n:')
for nn in (2,3,5,10,30,100,300,1000,3000,10000,30000,100000):
    j = np.searchsorted(ns,nn)
    if j<len(ns): print('   n=%6d  |H|=%.3e   n*|H|=%.3e   n^1.06|H|=%.3e'%(ns[j], abs(Hvals[j]), ns[j]*abs(Hvals[j]), ns[j]**1.06*abs(Hvals[j])), flush=True)
# empirical log-log slope
mask = (ns>=1000)
Acoef = np.polyfit(np.log(ns[mask]), np.log(np.abs(Hvals[mask])+1e-300),1)
print('log|H| vs log n slope for n>=1000: %.4f'%Acoef[0], flush=True)
np.savez(os.path.join(OUT,'hy_probe.npz'), ns=ns, H=Hvals, Dser=Dser, nv=nv)

# ---------- 3. K: triangle bound
Kb = MK/dt
absK = np.abs(Kb)
nb_ = np.abs(h)
K_tri = float(nb_ @ (absK @ nb_))/nv      # |<K>| <= this (normalized)
print('K numeric = %.6f ; triangle bound |K| <= %.6f'%(r32['K'], K_tri), flush=True)
# D triangle for comparison:
D_tri = float(nb_ @ (np.abs(MD/dt) @ nb_))/nv
print('D numeric = %.6f ; triangle bound |D| <= %.6f'%(r32['D'], D_tri), flush=True)
res = dict(ray=r32, Gcc=float(Gcc.real), Gram_ratio=sum2/Gcc.real**2, single=float((2/phi)*Gcc.real),
           P=(2/phi)*sum2/Gcc.real, D_series_total=float(Dser[-1]/nv), K_tri=K_tri, D_tri=D_tri,
           slope=float(Acoef[0]), top_rows=[[int(k),float(abs(Gc[k])),float(np.angle(Gc[k]/Gcc))] for k in ordw[:10]],
           cum=[float(x) for x in cum])
json.dump(res, open(os.path.join(OUT,'probe.json'),'w'), indent=1)
print('SAVED', flush=True)
