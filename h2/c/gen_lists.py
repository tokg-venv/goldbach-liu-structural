import sys, os, math, json
ROOT='/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想'
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT,'sprint','C'))
import numpy as np
import ll_core as LC

def win(lo, hi):
    m0 = max(1, (lo+1)//2)
    if m0 % 2 == 0: m0 += 1
    out = []; m = m0
    while 2*m < hi:
        out.append(2*m); m += 2
    return out

PR = [int(p) for p in LC.primes_upto(300000)]
PRA = np.array(PR)
def nextprime(x):
    i = int(np.searchsorted(PRA, x))
    return PR[min(i, len(PR)-1)]

shards = {}
shards["S1"] = win(6002, 6300)
shards["S2"] = win(20002, 20160)
S3 = win(50002, 50088)
extra = []
for target in [5e4, 1e5, 2e5]:
    p = nextprime(math.isqrt(int(target/2)))
    extra += [2*p*p]
for (p,q) in [(3,7),(3,11),(5,7),(7,11),(3,13),(5,13),(11,13),(3,17),(5,17),(7,17),(3,19),(11,19),(5,23),(13,23),(3,29),(7,31)]:
    N = 2*p*q
    if 6000 < N < 80000: extra.append(N)
for (p,q) in [(3,11),(5,7),(3,17),(5,11),(7,13)]:
    N = 2*p*p*q
    if 6000 < N < 80000: extra.append(N)
for m in [3**5*5, 3**2*5*7*11, 3*5*7*11*13, 3**2*5**2*7, 3*5*11*13, 3**2*5*11, 5*7*11*13, 3*5*7*11]:
    N = 2*m
    if N < 100000: extra.append(N)
extra = sorted(set(x for x in extra if x > 3000 and x not in S3))
S3 = S3 + extra
import collections
modcls = []
ps = [p for p in PR if 3000 <= p <= 12000]
for q in [3,4,5,7,11]:
    buckets = collections.defaultdict(list)
    for p in ps:
        buckets[p % q].append(p)
    for a in sorted(buckets):
        for p in buckets[a][:6]:
            N = 2*p
            if N not in modcls: modcls.append(N)
print("modcls count", len(modcls))
S3 = S3 + modcls
shards["S3"] = S3
S4 = [90014, 90026, 74986, 114994, 200006, 302642, 510510, 690690]
for x in np.geomspace(40000, 150000, 14):
    p = nextprime(int(x/2))
    N = 2*p
    if N not in S4: S4.append(N)
shards["S4"] = S4
outdir = os.path.join(ROOT,"h2","c","data")
os.makedirs(outdir, exist_ok=True)
tot = 0
for k, v in shards.items():
    v = sorted(set(int(x) for x in v))
    tot += len(v)
    with open(os.path.join(outdir, "%s_list.txt" % k), "w") as f:
        f.write(",".join(map(str,v)))
    print(k, len(v), v[:6], "...", v[-4:])
print("TOTAL", tot)
