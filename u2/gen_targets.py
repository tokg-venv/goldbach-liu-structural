"""u2/gen_targets.py -- choose new N targets for the cbar tail study (task-72).

Controlled-singular-series families N = K*p (p prime, p not dividing K), K in
{2,6,30,210,2310,30030,510510}: S(N) is constant inside a family, so each family is
an iid controlled sample of log cbar; these are the cleanest tail samples.
Cost ~ nch = phi(N)/2 = (phi(K)/2)(p-1).

Also emit dt=0.2/0.1 calibration pairs and a few smooth composite N near 1e6,1e7
(N even, N=2 mod 4 required).
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np

def phi_of(N):
    n = N; out = n; d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0: n //= d
            out -= out // d
        d += 1 if d == 2 else 2
    if n > 1: out -= out // n
    return out

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def next_prime_at_least(x):
    x = int(math.ceil(x))
    if x % 2 == 0: x += 1
    while not is_prime(x): x += 2
    return x

# families: (K, S_multiplier), S(N) = 2*C2 * prod_{q|K}(q-1)/(q-2)
FAM = [(2,1.0),(6,2.0),(30,2.0*4/3),(210,2.0*4/3*6/5),(2310,2.0*4/3*6/5*10/9),
       (30030,2.0*4/3*6/5*10/9*12/11),(510510,2.0*4/3*6/5*10/9*12/11*16/15)]

def family_targets(K, loN, hiN, count, rng):
    """choose count primes p with N=K*p in [loN,hiN], log-uniform spread + jitter."""
    plo, phi_ = int(math.ceil(loN / K)), int(hiN // K)
    pmin = max(plo, 3 if K == 2 else 5)
    if K % 3 == 0: pmin = max(pmin, 5 if K == 6 else 7)
    out = []
    logs = np.exp(np.linspace(math.log(pmin), math.log(phi_), count))
    for x in logs:
        jit = x * (1 + rng.uniform(-0.08, 0.08))
        p = next_prime_at_least(max(pmin, min(x * (1 + rng.uniform(-0.08, 0.08)), phi_)))
        if p <= phi_:
            out.append(K * p)
    return sorted(set(out))

rng = np.random.default_rng(20261127)
out = []
# ---- bulk: [1.0e5, 6e5], controlled families
plan1 = [(2, 1.0e5, 1.9e5, 14), (6, 1.1e5, 4.5e5, 18), (30, 1.5e5, 6.0e5, 16),
         (210, 2.0e5, 6.0e5, 12), (2310, 2.5e5, 6.0e5, 10), (30030, 3.0e5, 6.0e5, 8)]
# ---- mid: [6e5, 2.5e6]
plan2 = [(30, 6.5e5, 2.4e6, 8), (210, 6.5e5, 2.4e6, 8), (2310, 6.5e5, 2.4e6, 8),
         (30030, 6.5e5, 2.4e6, 6)]
seen = set()
for (K, lo, hi, cnt) in plan1 + plan2:
    for N in family_targets(K, lo, hi, cnt, rng):
        if N not in seen:
            out.append((N, 0.2, "fam%d" % K)); seen.add(N)
# ---- very large smooth composite N near 1e6..1e7 (N = 2 mod 4, N/2 odd)
def smooth_candidates(lo, hi, count, primes_max=23):
    """N=2*prod small odd prime powers, log-uniform in [lo,hi], N=2 mod 4."""
    import itertools
    cands = []
    odd_pr = [3,5,7,11,13,17,19,23,29,31]
    def rec(i, cur, depth):
        if cur > hi // 2: return
        if cur >= lo // 2 and cur > 1:
            cands.append(2 * cur)
        if depth >= 10 or i >= len(odd_pr): return
        q = odd_pr[i]
        v = cur
        e = 1
        while v * q <= hi // 2:
            v *= q
            rec(i + 1, v, depth + 1)
            rec(i, v, depth + 1)  # allow higher powers
            e += 1
            if e > 8: break
    rec(0, 1, 0)
    cands = sorted(set(c for c in cands if lo <= c <= hi and (c // 2) % 2 == 1))
    if not cands: return []
    idx = np.linspace(0, len(cands) - 1, min(count, len(cands))).astype(int)
    return [cands[i] for i in idx]

smooth = smooth_candidates(1.0e6, 4.0e6, 10) + smooth_candidates(4.0e6, 1.0e7, 4)
for N in smooth:
    if N not in seen:
        out.append((N, 0.2, "smooth")); seen.add(N)
# ---- dt=0.1 calibration pairs at a spread of N (recompute exact paper config)
cal = []
for K in (2, 6, 30, 210, 2310):
    lo = {"2": 1.05e5, "6": 1.2e5}.get(str(K), 2.0e5)
    cand = family_targets(K, lo, 5.0e5, 2, rng)
    cal.extend(cand[:2])
for N in sorted(set(cal))[:8]:
    out.append((N, 0.1, "cal01"))

with open(os.path.join(ROOT, "u2", "data", "targets_all.txt"), "w") as f:
    for N, dt, tag in sorted(out):
        f.write("%d %.2f %s\n" % (N, dt, tag))
# cost summary
from collections import defaultdict
agg = defaultdict(lambda: [0, 0.0, 0.0])
for N, dt, tag in out:
    nch = phi_of(N) / 2.0
    cost = nch * (1.0 if dt <= 0.101 else 0.55) * 2.2e-3
    k = tag if tag != "smooth" else "smooth"
    agg[k][0] += 1; agg[k][1] += cost; agg[k][2] += nch
tot = sum(v[1] for v in agg.values())
print("targets: %d   est.core_seconds=%.0f (=%.1f core-min; wall at 9 jobs=%.1f min)" % (len(out), tot, tot/60, tot/60/9))
for k, v in sorted(agg.items(), key=lambda kv: -kv[1][1]):
    print("  %-8s n=%3d  sum_nch=%9.0f  est=%6.0fs" % (k, v[0], v[2], v[1]))
