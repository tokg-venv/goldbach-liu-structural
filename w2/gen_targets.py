"""w2/gen_targets.py -- enumerate N=2p candidates in (35978, 70000] and write a seeded random scan order.

Reuses ll_core.primes_upto. Priority range per task: (35978, 70000].
The full enumeration is shuffled with a fixed seed so that any prefix is a uniform random subset of the
high-N stratum (unbiased if the scan stops early).
"""
import os, sys, random
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import ll_core as LC

LO, HI = 35978, 70000
ps = LC.primes_upto(HI // 2 + 2)
Ns = sorted(2 * p for p in ps if LO < 2 * p <= HI)
print("full enumeration:", len(Ns), "N in [%d,%d]" % (Ns[0], Ns[-1]))
rng = random.Random(20261128)
Ns_sh = Ns[:]
rng.shuffle(Ns_sh)
open(os.path.join(ROOT, "w2", "targets_high.txt"), "w").write("\n".join(map(str, Ns_sh)) + "\n")
print("wrote w2/targets_high.txt ; head:", Ns_sh[:10])
# quartile counts of the shuffled order (for stratified stopping check)
for k in range(4):
    print(" first %4d points cover N-quartile counts:" % ((k+1)*len(Ns_sh)//4),
          [sum(1 for x in Ns_sh[:(k+1)*len(Ns_sh)//4] if lo <= x < hi2) for lo, hi2 in
           [(35979, 44485), (44485, 52990), (52990, 61495), (61495, 70001)]])
