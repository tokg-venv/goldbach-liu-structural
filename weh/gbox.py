import math, json
import numpy as np
import gcalc as G
import gfast as GF

al0, be0, ga0 = 4/53., 4/33., 3/11.
print("== local box search around paper params at theta=1/2 (integrity check) ==")
best = None; count=0
for al in np.linspace(0.060, 0.095, 8):
    for be in np.linspace(0.095, 0.145, 8):
        for ga in np.linspace(0.230, 0.310, 9):
            if not (1/18 < al < be < 1/6 and 1/3-be < ga < 1/3):
                continue
            try:
                C = GF.constants_fast(al,be,ga,9/19.,0.5)['C_struct']
            except Exception:
                continue
            count += 1
            if best is None or C > best[0]:
                best = (C, al, be, ga)
Cpap = GF.constants_fast(al0,be0,ga0,9/19.,0.5)['C_struct']
print("  evaluated %d feasible points; paper C=%.5f ; best in box C=%.5f at (%.5f,%.5f,%.5f)  => gain %+.5f" % (count, Cpap, best[0], best[1], best[2], best[3], best[0]-Cpap))
print("  (a gain here would mean the paper's parameters are not locally optimal, i.e. our reconstructed")
print("   constraint set is incomplete -> free re-optimisation must NOT be trusted)")

# crossing points / price list (paper params fixed, H2 central and H1 conservative)
rows = json.load(open("curve_paperparams.json"))
def a_at(th, scen='H2'):
    d = GF.constants_fast(al0,be0,ga0,9/19.,th,scen)
    kap = G._switch_factor(th)
    L = d['C_struct']/(32*kap)
    return 1/(1-1/(1+math.exp(L)))
ths = np.linspace(0.5, 1.0, 1001)
aH2 = np.array([a_at(t,'H2') for t in ths])
aH1 = np.array([a_at(t,'H1') for t in ths])
print("\n== price list: which global level theta buys which a (paper params fixed) ==")
for target in [1.85,1.80,1.75,1.70,1.65,1.60,1.55,1.50,1.45]:
    out=[]
    for name, arr in (('H2',aH2),('H1',aH1)):
        idx = np.where(arr <= target)[0]
        out.append("%s: %s" % (name, ("theta=%.3f"%ths[idx[0]]) if len(idx) else "not reached (min a=%.3f)"%arr[-1]))
    print("  a=%s  ->  %s" % (target, " ; ".join(out)))
# slopes
for t0 in (0.5, 0.55, 0.6, 0.7, 0.8, 0.9):
    i = np.argmin(abs(ths-t0))
    sH2 = (aH2[min(i+25,len(ths)-1)]-aH2[i])/(ths[min(i+25,len(ths)-1)]-ths[i])
    sH1 = (aH1[min(i+25,len(ths)-1)]-aH1[i])/(ths[min(i+25,len(ths)-1)]-ths[i])
    print("  da/dtheta at theta=%.2f : H2 %+.3f  H1 %+.3f" % (t0, sH2, sH1))
json.dump(dict(box_best=best, box_count=count, paper_C=Cpap), open("box_check.json","w"), indent=1)
