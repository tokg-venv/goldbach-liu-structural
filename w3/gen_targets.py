"""w3/gen_targets.py -- build target lists for w3 (2p remainder, MinS rest, other sample).

Reuse policy:
  - u1/out/scan_2p_full.jsonl : 252 full-config 2p points (T=10, dt=0.1)
  - w1/out/scan_w1_s*.jsonl   : full-config points (T=10, dt=0.1), 2p family, N in [22028, 36000]
    (w1 same paper-convention pipeline; verified by w1 to agree with u1 on reused points)
Outputs:
  w3/targets_2p_rest.txt     -- 2p in [22028,30000] not covered by u1 or w1
  w3/targets_minS_rest.txt   -- MinS rest (N=2^a p^b, a>=1,b>=1) minus 2p, all 516
  w3/targets_other300.txt    -- random 300 from other even numbers
  w3/targets_t10_all.txt     -- concatenation (2p_rest + minS_rest + other300), shuffled within phase
  w3/coverage_report.json
"""
import os, sys, json, random, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C")]:
    sys.path.insert(0, d)
import scan_list as SL

N0, N1 = 22028, 30000

def load_Ns(paths):
    out = set()
    for p in paths:
        if not os.path.exists(p):
            continue
        for line in open(p):
            line = line.strip()
            if not line:
                continue
            try:
                out.add(int(json.loads(line)["N"]))
            except Exception:
                pass
    return out

# --- family enumerations (same functions as u1/scan_list.py) ---
all_even = SL.list_all(N0, N1)
minS_all = SL.list_minS(N0, N1)
minS_set = set(minS_all)
two_p = SL.list_2p(N0, N1)
two_p_set = set(two_p)
minS_rest = [N for N in minS_all if N not in two_p_set]
other = [N for N in all_even if N not in minS_set]

# --- reuse coverage for 2p ---
u1_2p = load_Ns([os.path.join(ROOT, "u1", "out", "scan_2p_full.jsonl")])
w1_all = load_Ns([os.path.join(ROOT, "w1", "out", "scan_w1_s0.jsonl"),
                  os.path.join(ROOT, "w1", "out", "scan_w1_s1.jsonl")])
covered_2p = (u1_2p | w1_all) & two_p_set
missing_2p = [N for N in two_p if N not in covered_2p]

# --- other sample: 300, fixed seed ---
rng = random.Random(20261127)
other300 = sorted(rng.sample(other, 300))

# --- shuffled phase lists (random order within each phase; unbiased if interrupted) ---
rng2 = random.Random(20261127)
t10 = list(missing_2p); rng2.shuffle(t10)
mS = list(minS_rest); rng2.shuffle(mS)
ot = list(other300); rng2.shuffle(ot)
t10_all = t10 + mS + ot

def dump(path, Ns):
    with open(path, "w") as f:
        for N in Ns:
            f.write("%d\n" % N)

dump(os.path.join(ROOT, "w3", "targets_2p_rest.txt"), t10)
dump(os.path.join(ROOT, "w3", "targets_minS_rest.txt"), mS)
dump(os.path.join(ROOT, "w3", "targets_other300.txt"), ot)
dump(os.path.join(ROOT, "w3", "targets_t10_all.txt"), t10_all)

rep = dict(N0=N0, N1=N1,
           n_even=len(all_even), n_2p=len(two_p), n_minS=len(minS_all),
           n_minS_rest=len(minS_rest), n_other=len(other),
           u1_2p=len(u1_2p & two_p_set), w1_in_range_2p=len(w1_all & two_p_set),
           covered_2p=len(covered_2p), missing_2p=len(missing_2p),
           other_sample=len(other300),
           total_t10_targets=len(t10_all))
# composition of minS_rest
def comp(Ns):
    c = {}
    for N in Ns:
        a = 0; m = N
        while m % 2 == 0:
            m //= 2; a += 1
        # b = exponent of odd prime power
        fo = SL.factor_odd(N)
        b = fo[0][1] if len(fo) == 1 else None
        key = "a=%d,b=%s" % (a, b)
        c[key] = c.get(key, 0) + 1
    return c
rep["minS_rest_composition"] = comp(minS_rest)
rep["other_composition_4div"] = sum(1 for N in other if N % 4 == 0)
rep["minS_rest_4div"] = sum(1 for N in minS_rest if N % 4 == 0)
rep["minS_rest_2mod4"] = sum(1 for N in minS_rest if N % 4 == 2)
with open(os.path.join(ROOT, "w3", "coverage_report.json"), "w") as f:
    json.dump(rep, f, indent=2)
print(json.dumps(rep, indent=2))
print("missing_2p Ns:", missing_2p)
