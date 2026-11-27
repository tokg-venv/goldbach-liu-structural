import math, json
import numpy as np
import gcalc as G
import gfast as GF

print("== term breakdown: paper params vs optimizer-found params (theta=1/2) ==")
for label, par in [("paper (4/53,4/33,3/11)", (4/53.,4/33.,3/11.)), ("opt-found (0.05556,0.13067,0.20277)", (0.05556,0.13067,0.20277))]:
    d = G.constants(*par, 9/19., 0.5)
    print("\n"+label)
    for k in ['g1','g2','g3','g4','g5','g6','g7','g8','g9','g10','g11','g12']:
        print("   %-4s %10.5f" % (k, d[k]))
    print("   C_struct %.5f  budget %.5f" % (d['C_struct'], d['budget']))

print("\n== fixed paper params: fine theta curve (H1 frozen g9,g10 ; H2 scaled) ==")
al, be, ga = 4/53., 4/33., 3/11.
thetas = [0.500,0.505,0.510,0.520,0.530,0.540,0.5556,0.575,0.600,0.650,0.700,0.750,0.800,0.850,0.900,0.950,0.999,1.000]
rows=[]
for th in thetas:
    d2 = GF.constants_fast(al,be,ga,9/19.,th,'H2')
    d1 = GF.constants_fast(al,be,ga,9/19.,th,'H1')
    kap = G._switch_factor(th)
    L2 = d2['C_struct']/(32*kap); L1 = d1['C_struct']/(32*kap)
    a2 = 1/(1-1/(1+math.exp(L2))); a1 = 1/(1-1/(1+math.exp(L1)))
    rows.append(dict(theta=th, C_H2=d2['C_struct'], C_H1=d1['C_struct'], a_H2=a2, a_H1=a1,
                     g3=d2['g3'], g7=d2['g7'], g4=d2['g4'], g5=d2['g5'], g6=d2['g6'], g9=d2['g9']))
    print("th=%.4f kap=%.4f | C(H2)=%7.4f a=%7.4f | C(H1)=%7.4f a=%7.4f | g3=%.4f g7=%.4f g4=%.3f g5=%.3f g6=%.3f g9=%.3f" % (
        th, kap, d2['C_struct'], a2, d1['C_struct'], a1, d2['g3'], d2['g7'], d2['g4'], d2['g5'], d2['g6'], d2['g9']))
json.dump(rows, open("curve_paperparams.json","w"), indent=1)
print("saved curve_paperparams.json")
