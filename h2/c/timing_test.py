import sys, os, math, time
ROOT = '/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想'
for d in [ROOT, os.path.join(ROOT,'sprint','C'), os.path.join(ROOT,'s','c'), os.path.join(ROOT,'r','n')]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import scan2p as SC

for N, dt in [(4006,0.1),(5006,0.1),(10006,0.1),(20014,0.1),(5006,0.2),(20014,0.2)]:
    t0=time.time(); r = SC.build_M(N, dt=dt); el=time.time()-t0
    print('N=%d dt=%g norm=%.7f delta=%.7f c=%.5f nch=%d t=%.1fs' % (N,dt,r['norm'],r['delta'],r['norm']/r['delta'],r['nch'],el), flush=True)
