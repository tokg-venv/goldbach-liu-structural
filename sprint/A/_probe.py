"""sprint/A/_probe.py -- 数值组件预检（非正式交付，仅用于验证核心管线）。

检查：
 1. ncore.odd_char_table 对 N=22054 / 30030 是否可用，nch 数；
 2. 论文口径 g_chi 的两条实现（直接模 N Hurwitz vs 本原+Euler 因子）一致性；
 3. Hurwitz zeta 在 |t|~60 的精度（对照 mpmath）；
 4. 阶跃公式 H(n)（解析）与 Gamma_N 直接数值积分的一致性。
"""
import sys, os, math, time
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in (ROOT, os.path.join(ROOT, "r", "n"), os.path.join(ROOT, "audit", "a")):
    if d not in sys.path:
        sys.path.insert(0, d)
import ll_core as LC
import ncore as NC
import mpmath as mp
mp.mp.dps = 30

print("[1] char tables", flush=True)
for N in (22054, 30030):
    t0 = time.time()
    a, CHI = NC.odd_char_table(N)
    print(f"  N={N}: na={len(a)} nch={CHI.shape[0]} (phi/2={NC.totient(N)//2}) "
          f"time={time.time()-t0:.2f}s", flush=True)

print("[2] g_chi two routes, N=22054", flush=True)
N = 22054
ss = np.array([0.10+0j, 0.10+3.3j, 0.125-7.1j, 0.10+20.0j, 0.125-60.0j, 0.60+5.0j])
t0 = time.time(); g1 = NC.g_paper_grid(N, ss, chunk=8); t1 = time.time()
t0b = time.time(); g2 = NC.g_euler_2p(N//2, ss, chunk=8); t1b = time.time()
print(f"  g_paper_grid {t1-t0:.2f}s, g_euler_2p {t1b-t0b:.2f}s", flush=True)
for i, s in enumerate(ss):
    d = np.abs(g1[i]-g2[i])
    print(f"  s={s}: max|g1-g2|={d.max():.3e}  rel={float(d.max()/np.abs(g1[i]).max()):.3e} "
          f"|g|~{np.abs(g1[i]).mean():.3f}", flush=True)

print("[3] Hurwitz vs mpmath at large |t|", flush=True)
for t in (0.0, 10.0, 60.0, 120.0):
    u = complex(0.6, t)
    a0 = np.array([1.0/30030.0, 7.0/30030.0, 0.3])
    z = LC.hurwitz(u, a0)
    ref = np.array([complex(mp.zeta(mp.mpc(u), mp.mpf(x))) for x in a0])
    print(f"  t={t:6.1f}: max|hurwitz-mp|={np.max(np.abs(z-ref)):.3e}", flush=True)

print("[4] step formula H(n) vs numerical Gamma_N integral", flush=True)
Xi = 6.0
alpha, beta = 1.0/math.log(22054), 0.125
T, dt = 80.0, 0.01
ts = np.arange(-T, T+dt/2, dt)

def psi_bump(tau, Xi):
    o = np.zeros_like(tau); m = np.abs(tau) < Xi
    o[m] = np.exp(-1.0/(1.0-(tau[m]/Xi)**2)); return o

tau = np.linspace(-Xi, Xi, 4001)
ps = psi_bump(tau, Xi)
wq = np.full(len(tau), tau[1]-tau[0]); wq[0]*=.5; wq[-1]*=.5
hs = np.array([(np.exp(1j*np.outer(ts, tau)) @ (ps*wq*np.exp(sg*tau)))/math.sqrt(2*math.pi)
               for sg in (alpha, beta)])

def H_step(n):
    out = 0.0+0j
    for c in (alpha, beta):
        # integral over tau in [-Xi, -log n] of psi(tau) e^{(1+2c)tau}
        m = tau <= -math.log(n)
        if not m.any(): continue
        out += math.sqrt(2*math.pi)*n*np.trapezoid(ps[m]*np.exp((1+2*c)*tau[m]), tau[m])
    return out

def H_num(n):
    out = 0.0+0j
    for i, c in enumerate((alpha, beta)):
        fac = np.conj(hs[i])/(1+c+1j*ts)
        out += n**(-c)*np.trapezoid(np.exp(-1j*math.log(n)*ts)*fac, ts)
    return out

for n in (2, 3, 7, 20, 100, 400, 1000, 3000):
    a_, b_ = H_step(n), H_num(n)
    print(f"  n={n:5d}: step={a_: .8f}  num={b_: .8f}  reldiff={abs(a_-b_)/max(abs(a_),1e-30):.3e}", flush=True)
print("PROBE DONE", flush=True)
