
import sys, os, math, json
sys.path.insert(0,"/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想/s2")
import numpy as np
import spec
d1 = spec.load_h9(2986)
ev = d1["ev"]; dsig = np.sort(np.abs(ev))[::-1]
print("N=2986 dt=0.1 T=10   ||T||=%.6f delta=%.6f"%(d1["norm"],d1["delta"]))
print("signed eig range: min=%.6f max=%.6f"%(ev[0],ev[-1]))
neg = ev[ev<0]; pos = ev[ev>0]
print("n neg=%d n pos=%d ; neg smallest-magnitude=%.3e pos smallest=%.3e"%(len(neg),len(pos),np.abs(neg).min(),pos.min()))
print("neg sorted by |.| descending:", np.round(np.sort(np.abs(neg))[::-1][:12],4))
print("pos sorted descending:", np.round(np.sort(pos)[::-1][:12],4))
print("\ncorrectly sorted sigma_k (dt=0.1):")
ks=list(range(1,41))+[45,50,60,70,80,90,100,120,140,160,180,200,250,300,350,400,401,402]
for k in ks:
    print("%4d  %.6e   ratio_prev=%.4f"%(k, dsig[k-1], dsig[k-1]/dsig[k-2] if k>1 else 1.0))
