
# -*- coding: utf-8 -*-
"""Li-Liu (1+1.9): independent recomputation of the 12-term balance + parameter optimisation.
All formulas from arXiv:2606.05224v2 (Lemma 2.2, (5.12),(5.16),(5.25),(5.27),(5.30),(5.32),
(5.41),(5.43),(5.45),(5.46),(5.48),(5.50)).
Recursion identities used to extend f,F beyond the printed ranges:
    sF(s) = 2e^g + int_2^{s-1} f(t)dt ,   s f(s) = int_1^{s-1} F(t)dt
(verified against Lemma 2.2 on the printed ranges).
"""
import math, json
import numpy as np
from scipy.integrate import quad

GAMMA = 0.5772156649015328606
EG    = math.exp(-GAMMA)
TWOEG = 2*math.exp(GAMMA)

# ---------- exact f,F on a fine grid by the recursions -----------
H = 0.002
NG = int(round(20.0/H))+1
_X = np.linspace(0.0, 20.0, NG)     # s-grid
_Fv = np.zeros(NG); _fv = np.zeros(NG)

def _build_exact():
    # F(s)=2e^g/s for 1<=s<=3 ; f(s)=2e^g log(s-1)/s for 2<=s<=4 (verified vs recursion)
    for i,x in enumerate(_X):
        if 1.0 <= x <= 3.0: _Fv[i] = TWOEG/x
        if 2.0 <= x <= 4.0:
            _fv[i] = TWOEG/x*math.log(x-1) if x > 2.0 else 0.0
    # march: for s>3 use F-identity; for s>4 use f-identity.
    # both need only values at t<=s-1, which are already filled.
    for i in range(1,NG):
        s = _X[i]
        if s > 3.0:
            j = min(int(round((s-1.0)/H)), i-1)
            tt = _X[:j+1]
            _Fv[i] = (TWOEG + np.trapezoid(_fv[:j+1], tt))/s
        if s > 4.0:
            j = min(int(round((s-1.0)/H)), i-1)
            k1 = int(round(1.0/H))
            tt = _X[k1:j+1]
            _fv[i] = np.trapezoid(_Fv[k1:j+1], tt)/s
_build_exact()

def f_ex(s):
    if s <= 2.0: return 0.0
    if s >= 19.9: return 1.0
    i = int(s/H); frac = (s-_X[i])/H
    return float(_fv[i]*(1-frac)+_fv[min(i+1,NG-1)]*frac)
def F_ex(s):
    if s < 1.0: return float('inf')
    if s >= 19.9: return 1.0
    i = int(s/H); frac = (s-_X[i])/H
    return float(_Fv[i]*(1-frac)+_Fv[min(i+1,NG-1)]*frac)

# ---------- paper convention (rigorous bounds inside printed ranges) ----------
def f_pap(s):
    if s <= 2.0: return 0.0
    if s <= 4.0: return TWOEG/s*math.log(s-1)
    if s <= 6.0:
        return TWOEG/s*(math.log(s-1)+quad(lambda t: quad(lambda u: math.log(u-1)/u,2,t-1,epsabs=1e-12)[0]/t, 3, s-1, epsabs=1e-12)[0])
    return 0.999895
def F_pap(s):
    if s < 1.0: return float('inf')
    if s <= 3.0: return TWOEG/s
    if s <= 5.0: return TWOEG/s*(1+quad(lambda t: math.log(t-1)/t,2,s-1,epsabs=1e-12)[0])
    if s <= 7.0:
        I1 = quad(lambda t: math.log(t-1)/t,2,s-1,epsabs=1e-12)[0]
        I2 = quad(lambda t: math.log(t-1)/t*quad(lambda u: math.log((u-1)/(t+1))/u, t+2, s-1, epsabs=1e-12)[0], 2, s-3, epsabs=1e-11)[0]
        return TWOEG/s*(1+I1+I2)
    return 1.000005

# ---------- the constants ----------
def make_constants(fF):
    f,F = fF
    def g1(a): return (2.0/a)*EG*f(0.5/a)
    def g2(b): return (2.0/b)*EG*f(0.5/b)
    def g3(tau): return 8.0*math.log((1.0-tau)/tau)
    def g4(a, upper=1.0/3.0):
        pts=[u for k in (1,3,5,7) for u in [0.5-k*a] if a<u<upper]
        return (2.0/a)*EG*quad(lambda u: F((0.5-u)/a)/u, a, upper, points=pts, epsabs=1e-13, epsrel=1e-12, limit=200)[0]
    def g5(a,c): return g4(a,c)
    def g6(a,b):
        ws=[0.5-k*a for k in (2,4,6) if 2*a<0.5-k*a<2*b]
        def integ(w):
            u1=max(a,w-b); u2=min(b,w/2.0)
            if u2<=u1: return 0.0
            return ((math.log(u2/(w-u2))-math.log(u1/(w-u1)))/w)*f((0.5-w)/a)
        return (2.0/a)*EG*quad(integ,2*a,2*b,points=ws,epsabs=1e-13,epsrel=1e-12,limit=200)[0]
    def g7(a,b,c):
        ws=[0.5-k*a for k in (2,4,6) if a+b<0.5-k*a<b+c]
        def integ(w):
            u1=max(a,w-c); u2=min(b,w-b)
            if u2<=u1: return 0.0
            return ((math.log(u2/(w-u2))-math.log(u1/(w-u1)))/w)*f((0.5-w)/a)
        return (2.0/a)*EG*quad(integ,a+b,b+c,points=ws,epsabs=1e-13,epsrel=1e-12,limit=200)[0]
    def g8(c): return 8.0*quad(lambda u: math.log((1-2*u)/u)/(u*(1-u)), c, 1.0/3.0, epsabs=1e-13, epsrel=1e-12)[0]
    def g9(a):
        core=lambda u: math.log(2-3*u)
        p1=(36.0/5.0)*quad(lambda u: core(u)/(u*(1-u)**2), a, 1.0/10.0, epsabs=1e-13, epsrel=1e-12)[0] if a<1/10 else 0.0
        p2=8.0*quad(lambda u: core(u)/(u*(1-u)), max(1/10,a), 1.0/3.0, epsabs=1e-13, epsrel=1e-12)[0]
        return p1+p2
    def g10(b,c): return 8.0*quad(lambda u: math.log((1-u-c)/c)/(u*(1-u)), b, c, epsabs=1e-13, epsrel=1e-12)[0]
    def _M2(beta,X): return (X*(math.log(X)**2-2*math.log(X)+2)-2)/(2*beta)
    def _M1(beta,X): return (X*math.log(X)-X+1)/beta
    def g11(a,b):
        A=min(1/10,b)
        I1=quad(lambda t:_M2(b,b/t)/(t*(1-t)), a, A, epsabs=1e-13, epsrel=1e-12)[0] if a<A else 0.0
        lo=max(1/10,a)
        I2=quad(lambda t:_M2(b,b/t)/t, lo, b, epsabs=1e-13, epsrel=1e-12)[0] if lo<b else 0.0
        return 0.561522*((36.0/5.0)*I1+8.0*I2)
    def g12(a,b,c):
        A=min(1/10,b)
        I1=quad(lambda t:_M1(b,b/t)/(t*(1-t)), a, A, epsabs=1e-13, epsrel=1e-12)[0] if a<A else 0.0
        lo=max(1/10,a)
        I2=quad(lambda t:_M1(b,b/t)/t, lo, b, epsabs=1e-13, epsrel=1e-12)[0] if lo<b else 0.0
        return math.log(c/b)*(0.561990*(36.0/5.0)*I1+0.564383*8.0*I2)
    def Cstruct(a,b,c): 
        return 3*g1(a)+g2(b)-g4(a)-g5(a,c)+g6(a,b)+g7(a,b,c)-2*g8(c)-g9(a)-g10(b,c)-g11(a,b)-g12(a,b,c)
    return dict(g1=g1,g2=g2,g3=g3,g4=g4,g5=g5,g6=g6,g7=g7,g8=g8,g9=g9,g10=g10,g11=g11,g12=g12,C=Cstruct)

def astar(C):
    tau = 1.0/(1.0+math.exp(C/32.0))
    return 1.0/(1.0-tau), tau

if __name__ == "__main__":
    A,B,C = 4/53,4/33,3/11
    print("check recursions: f(6)=%.9f f(4.125)=%.9f  F(7)=%.9f F(5)=%.9f"%(f_ex(6),f_ex(4.125),F_ex(7),F_ex(5)))
    print("paper: f(6)>=0.999895 F(7)<=1.000005 ; f_pap(6)=%.9f F_pap(7)=%.9f"%(f_pap(6),F_pap(7)))
    paper = dict(g1=14.87710,g2=9.11587,g3=0.84289,g4=23.60636,g5=19.51976,
                 g6=1.63357,g7=3.79029,g8=0.60962,g9=5.27231,g10=5.40996,g11=0.10191,g12=0.66821)
    for lab,mk in (("paper-convention",make_constants((f_pap,F_pap))),("exact f,F",make_constants((f_ex,F_ex)))):
        vals=dict(g1=mk['g1'](A),g2=mk['g2'](B),g3=mk['g3'](9/19),g4=mk['g4'](A),g5=mk['g5'](A,C),
                  g6=mk['g6'](A,B),g7=mk['g7'](A,B,C),g8=mk['g8'](C),g9=mk['g9'](A),g10=mk['g10'](B,C),
                  g11=mk['g11'](A,B),g12=mk['g12'](A,B,C))
        pos=3*vals['g1']+vals['g2']+vals['g6']+vals['g7']
        neg=4*vals['g3']+vals['g4']+vals['g5']+2*vals['g8']+vals['g9']+vals['g10']+vals['g11']+vals['g12']
        Cs=mk['C'](A,B,C); a_s=astar(Cs)[0]
        print("\n=== %s ==="%lab)
        print("%-4s %14s %12s %12s"%("term","recomputed","paper","diff"))
        for k in paper: print("%-4s %14.9f %12.5f %12.2e"%(k,vals[k],paper[k],vals[k]-paper[k]))
        print("positive=%.9f negative=%.9f balance=%.9f C_struct=%.9f a*=%.9f"%(
              pos,neg,pos-neg,Cs,a_s))
        if lab=="paper-convention": json.dump(dict(vals=vals,pos=pos,neg=neg,balance=pos-neg,C=Cs,astar=a_s), open("sieve/d/repro_paperconv.json","w"), indent=1)
        else: json.dump(dict(vals=vals,pos=pos,neg=neg,balance=pos-neg,C=Cs,astar=a_s), open("sieve/d/repro_exact.json","w"), indent=1)
    # paper printed numbers arithmetic
    Pv = dict(g1=14.87710,g2=9.11587,g3=0.84289,g4=23.60636,g5=19.51976,g6=1.63357,g7=3.79029,
              g8=0.60962,g9=5.27231,g10=5.40996,g11=0.10191,g12=0.66821)
    pos=3*Pv['g1']+Pv['g2']+Pv['g6']+Pv['g7']; neg=4*Pv['g3']+Pv['g4']+Pv['g5']+2*Pv['g8']+Pv['g9']+Pv['g10']+Pv['g11']+Pv['g12']
    Cp=pos-neg+4*Pv['g3']
    print("\n=== arithmetic from printed numbers (sieve-a cross-check) ===")
    print("positive=%.5f negative=%.5f balance=%.5f C_struct=%.5f a*=%.6f"%(pos,neg,pos-neg,Cp,astar(Cp)[0]))
    print("need C for a=1.894: %.6f ; gap=%.6f"%(32*math.log((1-0.472016895)/0.472016895), 32*math.log((1-0.472016895)/0.472016895)-Cp))
