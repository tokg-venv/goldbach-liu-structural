"""u1/scan_list.py -- sequential priority scan of ||T_N|| (single process, low resource).

Usage: scan_list.py <listname> <T> <dt> <outfile> <seed>
listname: 2p | 4p | minS | all | mix
Writes JSONL incrementally, prints running rate.
"""
import sys, os, math, json, time, random
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1")]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import genchar as GC

__file_dir__ = os.path.join(ROOT, "u1")

def is_prime(p):
    if p < 2: return False
    if p % 2 == 0: return p == 2
    d = 3
    while d*d <= p:
        if p % d == 0: return False
        d += 2
    return True

def factor_odd(n):
    out = []; d = 3
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0: n //= d; e += 1
            out.append((d, e))
        d += 2
    if n > 1: out.append((n, 1))
    return out

def SB(N):  # singleton product
    return LC.S_ser(N)

def list_2p(N0, N1):
    return [2*p for p in LC.primes_upto(N1//2) if N0 <= 2*p <= N1]

def list_4p(N0, N1):
    return [4*p for p in LC.primes_upto(N1//4) if N0 <= 4*p <= N1]

def list_minS(N0, N1):
    """minimal S = 2C2: N = 2^a * p^b (a>=1, p odd prime, b>=1)."""
    out = set()
    pow2 = 1
    while 2*pow2 <= N1:
        pow2 *= 2
        p = 3
        while p*pow2 <= N1:
            if is_prime(p):
                q = p
                while q*pow2 <= N1:
                    N = q*pow2
                    if N0 <= N <= N1: out.add(N)
                    q *= p
            p += 2
        # p ranges: only need p <= N1/pow2
    return sorted(out)

def list_all(N0, N1):
    return list(range(N0 if N0 % 2 == 0 else N0+1, N1+1, 2))

def list_minS_no2p(N0, N1):
    s2 = set(list_2p(N0, N1))
    return [N for N in list_minS(N0, N1) if N not in s2]

def list_other_sample(N0, N1, k=300, seed=0):
    lm = set(list_minS(N0, N1))
    rest = [N for N in list_all(N0, N1) if N not in lm]
    rng = random.Random(seed)
    return sorted(rng.sample(rest, min(k, len(rest))))

def list_from_full_sample(k=50, seed=1):
    p = os.path.join(ROOT, "u1", "out", "scan_2p_full.jsonl")
    Ns = []
    if os.path.exists(p):
        for line in open(p):
            try: Ns.append(int(json.loads(line)["N"]))
            except Exception: pass
    rng = random.Random(seed)
    return sorted(rng.sample(Ns, min(k, len(Ns))))

def list_minS_no2p_sample(k=250, seed=0):
    lm = list_minS_no2p(22028, 30000)
    rng = random.Random(seed)
    return sorted(rng.sample(lm, min(k, len(lm))))

def list_other_sample_k(k, seed=0):
    lm = set(list_minS(22028, 30000))
    rest = [N for N in list_all(22028, 30000) if N not in lm]
    rng = random.Random(seed)
    return sorted(rng.sample(rest, min(k, len(rest))))

def make_list3(name, N0=22028, N1=30000):
    if name == "2p": return list_2p(N0, N1)
    if name == "4p": return list_4p(N0, N1)
    if name == "minS": return list_minS(N0, N1)
    if name == "minS_no2p": return list_minS_no2p(N0, N1)
    if name == "minS_no2p_s250": return list_minS_no2p_sample(250, 0)
    if name == "minS_no2p_s200": return list_minS_no2p_sample(200, 0)
    if name == "other_sample100": return list_other_sample_k(100, 0)
    if name == "from_full_sample40": return list_from_full_sample(40, 1)
    if name == "other_sample": return list_other_sample(N0, N1, 300, 0)
    if name == "other_sample150": return list_other_sample_k(150, 0)
    if name == "from_full_sample": return list_from_full_sample(50, 1)
    if name == "all": return list_all(N0, N1)
    raise ValueError(name)

def make_list2(name, N0=22028, N1=30000):
    return make_list3(name, N0, N1)

def _unused_make_list2(name, N0=22028, N1=30000):
    if name == "2p": return list_2p(N0, N1)
    if name == "4p": return list_4p(N0, N1)
    if name == "minS": return list_minS(N0, N1)
    if name == "minS_no2p": return list_minS_no2p(N0, N1)
    if name == "other_sample": return list_other_sample(N0, N1, 300, 0)
    if name == "all": return list_all(N0, N1)
    raise ValueError(name)


def h_of(N): return math.log(math.log(N))

def measure(N, T, dt, alpha=None):
    t0 = time.time()
    if alpha is None: alpha = 1.0/math.log(N)
    r = GC.build_M(int(N), alpha=alpha, T=T, dt=dt)
    SN = r["SN"]; delta = r["delta"]; norm = r["norm"]
    logN = math.log(N); h = h_of(N)
    eta = h*h*logN**3/(N*SN)
    feasible = eta <= 0.25
    Theta = 1.0/(2.0*math.sqrt(eta*(1.0-eta))) if feasible else float("nan")
    c = norm/delta
    return dict(N=int(N), SN=SN, delta=delta, normT=norm, c=c, h=h, logN=logN,
                eta=eta, feasible=int(feasible), Theta=Theta,
                rho=(c/Theta) if feasible else float("nan"),
                phiN=r["phiN"], nch=r["nch"], herm=r["herm"],
                T=T, dt=dt, secs=time.time()-t0,
                fam=("2p" if is_prime(N//2) and N % 4 == 2 else ("4p" if N % 4 == 0 and is_prime(N//4) else ("minS" if len(factor_odd(N)) == 1 else "other"))))

if __name__ == "__main__":
    name = sys.argv[1]; T = float(sys.argv[2]); dt = float(sys.argv[3])
    out = sys.argv[4]; seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    N0 = int(sys.argv[6]) if len(sys.argv) > 6 else 22028
    N1 = int(sys.argv[7]) if len(sys.argv) > 7 else 30000
    Ns = make_list2(name, N0, N1)
    rng = random.Random(seed); rng.shuffle(Ns)
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try: done.add(json.loads(line)["N"])
            except Exception: pass
    todo = [N for N in Ns if N not in done]
    print("list=%s n=%d todo=%d T=%g dt=%g seed=%d" % (name, len(Ns), len(todo), T, dt, seed), flush=True)
    t_start = time.time(); t_last = t_start
    with open(out, "a") as f:
        for i, N in enumerate(todo):
            try:
                rec = measure(N, T, dt)
            except Exception as e:
                print("N=%d FAIL %r" % (N, e), flush=True); continue
            f.write(json.dumps(rec) + chr(10)); f.flush()
            now = time.time(); rate = (now - t_start)/(i+1)
            print("[%d/%d] N=%d fam=%s c=%.5f Theta=%.5f rho=%.4f secs=%.1f rate=%.1fs/N eta_rem=%.0fm" % (
                i+1, len(todo), N, rec["fam"], rec["c"], rec["Theta"], rec["rho"], rec["secs"],
                rate, rate*(len(todo)-i-1)/60.0), flush=True)
    print("DONE %.0fs" % (time.time()-t_start), flush=True)
