"""v1/make.py -- build E,P,D,K matrices for a given N,T,dt and save."""
import sys, os, math, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,"r","n")); sys.path.insert(0, os.path.join(ROOT,"s","e"))
import numpy as np, ncore as NC, ncore_fix; ncore_fix.patch(NC)
N=int(sys.argv[1]); T=float(sys.argv[2]); dt=float(sys.argv[3]); tag=sys.argv[4]
t0=time.time()
d=NC.build_M(N, 1.0/math.log(N), beta=0.125, T=T, dt=dt, gmode="direct", verbose=True, return_parts=True)
M=d["M"]; s=d["s"]; ts=d["ts"]; dt=d["dt"]; nt=d["nt"]
den=(1.0+s)[:,None]*np.conj(1.0+s)[None,:]
E=M*den/dt
np.savez_compressed(os.path.join(ROOT,"v1",f"parts_{tag}.npz"), E=E, P=d["P"], D=d["D"], K=d["K"],
                    s=s, ts=ts, den=den, delta=d["delta"], dt=dt, N=N)
print("saved", tag, "secs", round(time.time()-t0,1), flush=True)
