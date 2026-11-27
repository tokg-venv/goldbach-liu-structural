
import sys, os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import ll_core as LC, numpy as np, math
PR = LC.primes_upto(600000)
def near(x):
    i = int(np.searchsorted(PR, x)); return int(min(PR[max(i-1,0):i+2], key=lambda p: abs(p-x)))
targets = [40000,60000,90000,140000,200000,300000,500000,700000,1000000]
print("2p:", [(2*near(t//2), near(t//2)) for t in targets])
# family B: 2*3*5*7*11*13*p
for p in [17,19,23,29,31]:
    N = 2*3*5*7*11*13*p
    print("B", p, N, "phi=", N//2 if False else None)
# 2p^2
for p in [223,389,701]:
    N=2*p*p; print("2p2", p, N)
