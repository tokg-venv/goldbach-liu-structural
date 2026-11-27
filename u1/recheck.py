"""u1/recheck.py -- recheck tight points at T=20, dt=0.1 (T-systematic check)."""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "u1")]:
    sys.path.insert(0, d)
import numpy as np
import ll_core as LC
import genchar as GC

def h_of(N): return math.log(math.log(N))

def one(N, T, dt):
    t0 = time.time()
    r = GC.build_M(int(N), T=T, dt=dt)
    SN = r["SN"]; delta = r["delta"]; norm = r["norm"]
    logN = math.log(N); h = h_of(N)
    eta = h*h*logN**3/(N*SN)
    Theta = 1.0/(2.0*math.sqrt(eta*(1.0-eta)))
    return dict(N=int(N), SN=SN, delta=delta, normT=norm, c=norm/delta,
                Theta=Theta, rho=(norm/delta)/Theta, eta=eta, T=T, dt=dt,
                secs=time.time()-t0)

if __name__ == "__main__":
    T = float(sys.argv[1]); dt = float(sys.argv[2]); out = sys.argv[3]
    Ns = [int(x) for x in sys.argv[4].split(",")]
    for N in Ns:
        rec = one(N, T, dt)
        print("N=%d T=%g dt=%g c=%.5f Theta=%.5f rho=%.4f [%.1fs]" % (
            N, T, dt, rec["c"], rec["Theta"], rec["rho"], rec["secs"]), flush=True)
        with open(out, "a") as f: f.write(json.dumps(rec)+chr(10)); f.flush()
