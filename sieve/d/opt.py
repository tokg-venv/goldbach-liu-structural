
# -*- coding: utf-8 -*-
"""Robust optimisation of (alpha,beta,gamma) in the fixed 12-term framework."""
import math, json, sys
import numpy as np
from scipy.optimize import minimize_scalar, minimize
sys.path.insert(0,'sieve/d')
import repro as R
mk = R.make_constants((R.f_ex, R.F_ex))

def wbound(u):
    if u >= 3.5: return 0.561522
    if u >= 3.16: return 0.561990
    return 0.564383
def g11_gen(a,b):
    A=min(1/10,b)
    M2=lambda X: (X*(math.log(X)**2-2*math.log(X)+2)-2)/(2*b)
    I1=R.quad(lambda t:M2(b/t)/(t*(1-t)), a, A, epsabs=1e-10, epsrel=1e-9)[0] if a<A else 0.0
    lo=max(1/10,a)
    I2=R.quad(lambda t:M2(b/t)/t, lo, b, epsabs=1e-10, epsrel=1e-9)[0] if lo<b else 0.0
    return wbound((1-A-3*b)/b)*(36.0/5.0)*I1 + (wbound((1-4*b)/b)*8.0*I2 if lo<b else 0.0)
def g12_gen(a,b,c):
    A=min(1/10,b)
    M1=lambda X: (X*math.log(X)-X+1)/b
    I1=R.quad(lambda t:M1(b/t)/(t*(1-t)), a, A, epsabs=1e-10, epsrel=1e-9)[0] if a<A else 0.0
    lo=max(1/10,a)
    I2=R.quad(lambda t:M1(b/t)/t, lo, b, epsabs=1e-10, epsrel=1e-9)[0] if lo<b else 0.0
    return math.log(c/b)*(wbound((1-A-2*b-c)/b)*(36.0/5.0)*I1 + (wbound((1-3*b-c)/b)*8.0*I2 if lo<b else 0.0))
def Cgen(a,b,c):
    return (3*mk['g1'](a)+mk['g2'](b)-mk['g4'](a)-mk['g5'](a,c)+mk['g6'](a,b)+mk['g7'](a,b,c)
            -2*mk['g8'](c)-mk['g9'](a)-mk['g10'](b,c)-g11_gen(a,b)-g12_gen(a,b,c))
def astar(C):
    tau=1.0/(1.0+math.exp(C/32.0)); return 1.0/(1.0-tau)

def best_alpha(b,c,lo=1/18+1e-4,hi=None):
    hi=hi or b*0.999
    f=lambda a: -Cgen(a,b,c) if a>lo+1e-9 and a<hi-1e-9 else 1e3
    # coarse then golden
    xs=np.linspace(lo+1e-4,hi-1e-4,25); vals=[f(x) for x in xs]
    i=int(np.argmin(vals)); 
    a0=xs[i]; w=(xs[min(i+1,24)]-xs[max(i-1,0)])/2
    r=minimize_scalar(f,bounds=(max(lo+1e-5,a0-w),min(hi-1e-5,a0+w)),method='bounded',options=dict(xatol=1e-7))
    return r.x,-r.fun

# grid over beta,gamma with alpha optimised inside
print("grid scan: beta x gamma (alpha optimised inside)")
res=[]
for b in np.arange(0.100,0.142,0.004):
    for c in np.arange(max(b,1/3-b)+0.003,0.331,0.008):
        a,v=best_alpha(b,c)
        res.append((v,a,b,c))
res.sort(reverse=True)
for v,a,b,c in res[:8]:
    print("  C=%.6f a=%.6f b=%.6f g=%.6f a*=%.7f"%(v,a,b,c,astar(v)))
print()
# coordinate ascent refinement from top-3 grid points
def refine(a,b,c,it=6):
    for _ in range(it):
        a=Cgen(b,c) if False else a
        # alpha
        a,_=best_alpha(b,c)
        # beta (search on grid, keep feasible)
        bb=np.linspace(max(1/18+0.005,a+0.002), min(1/6-1e-4, 1/2-c+1e-4), 25)
        vals=[]
        for x in bb:
            try: vals.append((Cgen(a,x,c),x))
            except Exception: vals.append((-1e9,x))
        bv,bx=max(vals); b=bx
        # gamma
        cc=np.linspace(max(b,1/3-b)+1e-3, 1/3-1e-4, 30)
        vals=[]
        for x in cc:
            try: vals.append((Cgen(a,b,x),x))
            except Exception: vals.append((-1e9,x))
        cv,cx=max(vals); c=cx
    return Cgen(a,b,c),a,b,c
best=None
for v,a,b,c in res[:4]:
    out=refine(a,b,c)
    if best is None or out[0]>best[0]: best=out
v,a,b,c=best
print("REFINED OPTIMUM: C_struct=%.9f  alpha=%.7f beta=%.7f gamma=%.7f -> a*=%.8f"%(v,a,b,c,astar(v)))
Cp=Cgen(4/53,4/33,3/11); ap=astar(Cp)
need=32*math.log((1-0.894/1.894)/(0.894/1.894))
print("paper params (exact evaluation): C=%.9f a*=%.9f"%(Cp,ap))
print("optimisation gain dC=%.6f  => da*=%.6f (a* %.9f -> %.9f)"%(v-Cp, ap-astar(v), ap, astar(v)))
print("C needed for a=1.894: %.6f ; remaining gap after optimisation = %.6f"%(need, need-v))
print("relative to 4g3(tau_1.894)=%.6f : need %.2f%% reduction of G3 constant"%(4*8*math.log((1-0.894/1.894)/(0.894/1.894)), 100*(need-v)/(4*8*math.log((1-0.894/1.894)/(0.894/1.894)))))
# switching sum at the optimum (4g3+2g8+g9+g10)
tau=0.894/1.894
sw=4*mk['g3'](tau)+2*mk['g8'](c)+mk['g9'](a)+mk['g10'](b,c)
print("switching-term total at a=1.894 (4g3+2g8+g9+g10)=%.6f ; needed fractional improvement = %.3f%%"%(sw,100*(need-v)/sw))
json.dump(dict(paperC=Cp,paper_astar=ap,bestC=v,params=[a,b,c],best_astar=astar(v),need1894=need,
               gap=need-v,gain=v-Cp,switch_total=sw),open("sieve/d/opt.json","w"),indent=1)
