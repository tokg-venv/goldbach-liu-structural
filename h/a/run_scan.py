
import sys, os, math, json, time, resource, platform
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"sprint","C"), os.path.join(ROOT,"s","c"), os.path.join(ROOT,"r","n")]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import scan2p as SC
OUT = os.path.join(ROOT, "h", "a", "data"); os.makedirs(OUT, exist_ok=True)

def peak_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r/(1024.0*1024.0) if platform.system()=="Darwin" else r/1024.0

def run_one(N, tag, family, T=10.0, dt=0.1, evsave=20):
    t0 = time.time()
    ci = SC.char_data(N)
    r = SC.build_M(N, alpha=1.0/math.log(N), charinfo=ci, T=T, dt=dt)
    rec = dict(N=int(N), tag=tag, family=family, S=r["SN"], alpha=r["alpha"], T=T, dt=dt,
               phi2=r["phi2"], nch=int(r["nch"]), n=int(r["n"]), delta=r["delta"],
               norm=r["norm"], c=r["norm"]/r["delta"], herm=r["herm"],
               secs=round(time.time()-t0,2), peak_mb=round(peak_mb(),1),
               ts=time.strftime("%H:%M:%S"))
    with open(os.path.join(OUT, "scan_%s.jsonl" % tag), "a") as f:
        f.write(json.dumps(rec)+"\n")
    print(json.dumps(rec), flush=True)
    return rec

if __name__ == "__main__":
    tag = sys.argv[1]; T = float(sys.argv[2]); dt = float(sys.argv[3])
    fam = sys.argv[4]
    Ns = [int(x) for x in sys.argv[5].split(",")]
    for N in Ns:
        try:
            run_one(N, tag, fam, T=T, dt=dt)
        except Exception as e:
            print("N=%d FAIL %r" % (N, e), flush=True)
