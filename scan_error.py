
import numpy as np, math, json
exec(open('exp_goldbach_error.py').read().split("print(\"c_phi")[0])

def run(N):
    S = sing_series(N); G,_ = G_of(N); cS = cphi*S; e = G-cS
    L = math.log(N); d = math.sqrt(S/N)*L**1.5
    return dict(N=N,S=S,G=G,err=e,delta=d,ratio=e/d,scaled=abs(e)*math.sqrt(N)/L)

Ns = sorted(set([int(N) for N in np.unique(np.round(np.logspace(4, math.log10(2_000_000), 90))) if N%2==0]))
out = [run(N) for N in Ns]
json.dump(out, open('scan.json','w'))
import statistics
rat = [abs(o['ratio']) for o in out]
sc  = [o['scaled'] for o in out]
print("n =", len(out))
print("|err|/delta:  median %.3f  max %.3f" % (statistics.median(rat), max(rat)))
print("|err|*sqrtN/logN: median %.3f  min %.3f  max %.3f" % (statistics.median(sc), min(sc), max(sc)))
xs = np.log([o['N'] for o in out]); ys = np.log([abs(o['err']) for o in out if o['err']!=0])
A = np.vstack([xs[:len(ys)], np.ones(len(ys))]).T
slope, inter = np.linalg.lstsq(A, ys, rcond=None)[0]
print("log|err| ~ %.3f * log N + %.3f  => |err| ~ N^%.3f" % (slope, inter, slope))
for o in out[::12]:
    print(f"N={o['N']:>8} S={o['S']:6.3f} err={o['err']:+.3e} ratio={o['ratio']:+.3f} scaled={o['scaled']:.3f}")
