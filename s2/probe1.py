
import sys, os, math, json
sys.path.insert(0,"/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想/s2")
import numpy as np
import spec
d1 = spec.load_h9(2986)
d2 = spec.load_s2(2986, 0.05, 10.0)
print("N=2986  ||T||: dt=0.1 %.6f  dt=0.05 %.6f  (baseline 0.621032)" % (d1["norm"], d2["norm"]))
print("delta=%.6f" % d1["delta"])
ks = [1,2,3,4,5,6,7,8,10,12,15,20,30,40,50,70,100,130,160,200,250,300,350,400,500,600,700,800]
print("\n k     sig(dt=.1)   sig(dt=.05)    ratio    sig.1/sig1     sig.05/sig1")
for k in ks:
    a = d1["sig"][k-1] if k<=len(d1["sig"]) else np.nan
    b = d2["sig"][k-1] if k<=len(d2["sig"]) else np.nan
    print("%4d  %.6e  %.6e   %8.4f   %.6e   %.6e" % (k, a, b, b/a if a>0 else np.nan, a/d1["sig"][0], b/d2["sig"][0]))
print("\n--- effective ranks ---")
for tag,d in [("N2986 dt.1",d1),("N2986 dt.05",d2)]:
    print(tag, json.dumps(spec.ranks(d["sig"]), indent=1))
print("\n--- local theta (dt=0.1 / dt=0.05) ---")
ks2=[2,3,5,8,10,15,20,30,50,80,100,150,200,300]
t1 = spec.local_theta(d1["sig"], ks2); t2 = spec.local_theta(d2["sig"], ks2)
for k in ks2:
    print(k, round(t1[k],4), round(t2.get(k,float('nan')),4))
print("\n--- global power fits ---")
for tag,d in [("N2986 dt.1",d1),("N2986 dt.05",d2)]:
    for (a,b) in [(2,10),(2,50),(2,200),(10,100),(50,200),(100,300)]:
        if b<=len(d["sig"]):
            print(tag, (a,b), json.dumps(spec.fit_power(d["sig"],a,b)))
