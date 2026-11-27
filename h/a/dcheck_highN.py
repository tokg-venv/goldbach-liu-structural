
import sys, os, math
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"sprint","C"), os.path.join(ROOT,"s","c")]:
    sys.path.insert(0,d)
import numpy as np
import ll_core as LC
import scan2p as SC
for N in [300002, 700006]:
    w=np.array([0.152+0j, 0.152+0.5j, 0.09-1.2j])
    t0=__import__("time").time()
    Ddirect=LC.D_N_grid(w,N)
    t1=__import__("time").time()
    Dman=SC.pieces_fast(w,N)[0]
    print("N=%d  max|D_manual - LC.D_N_grid(w,N)| = %.3e (rel %.2e)  [LC %.1fs]"%(N, np.abs(Dman-Ddirect).max(), np.abs(Dman-Ddirect).max()/np.abs(Ddirect).max(), t1-t0), flush=True)
