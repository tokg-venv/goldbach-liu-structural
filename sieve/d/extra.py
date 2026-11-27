
import math, json, sys
sys.path.insert(0,'sieve/d')
import repro as R
mk = R.make_constants((R.f_ex,R.F_ex)); EG=R.EG
P=dict(a=0.0749350,b=0.1180162,c=0.2687278)
Cp=dict(a=4/53,b=4/33,c=3/11)
def floors(p):
    a,b,c=p['a'],p['b'],p['c']
    g4F1=(2/a)*EG*math.log(1/(3*a))
    g5F1=(2/a)*EG*math.log(c/a)
    g6F1=(2/a)*EG*0.5*math.log(b/a)**2
    g7F1=(2/a)*EG*math.log(c/b)*math.log(b/a)
    return dict(g4F1=g4F1,g5F1=g5F1,g6F1=g6F1,g7F1=g7F1)
print("paper params floors:", {k:round(v,5) for k,v in floors(Cp).items()})
print("g4=%.6f g5=%.6f g6=%.6f g7=%.6f"%(mk['g4'](4/53),mk['g5'](4/53,3/11),mk['g6'](4/53,4/33),mk['g7'](4/53,4/33,3/11)))
print("=> max gain from F->1 in G4+G5: %.6f (sieve-c claimed 8.49)"%((mk['g4'](4/53)-floors(Cp)['g4F1'])+(mk['g5'](4/53,3/11)-floors(Cp)['g5F1'])))
print("optimised params floors:", {k:round(v,5) for k,v in floors(P).items()})
print("g4=%.6f g5=%.6f"%(mk['g4'](P['a']),mk['g5'](P['a'],P['c'])))
# maximal combinatorial ceiling: all F->1 (2e^g -> 1) and f->1
g11=0.101903384; g12=0.668200337
def Cmax(p):
    a,b,c=p['a'],p['b'],p['c']; fl=floors(p)
    g3=8*math.log((1-0.894/1.894)/(0.894/1.894))  # not used
    s=1/(2*math.exp(R.GAMMA))  # 2e^g -> 1 factor
    g8=(4*EG)*0.0761995 if False else 2.2462*0  # placeholder
    # g8(x)=8*I ; F->1 => 4e^{-g}*I  where I = 0.0761995 (3/11 value) but gamma varies
    from scipy.integrate import quad
    I8=quad(lambda u: math.log((1-2*u)/u)/(u*(1-u)), c, 1/3)[0]
    g9F1=(4*EG*0.9)*quad(lambda u: math.log(2-3*u)/(u*(1-u)**2), a, 1/10)[0]+(4*EG)*quad(lambda u: math.log(2-3*u)/(u*(1-u)), 1/10,1/3)[0]
    g10F1=(4*EG)*quad(lambda u: math.log((1-u-c)/c)/(u*(1-u)), b,c)[0]
    return (3*((2/a)*EG)+((2/b)*EG)-fl['g4F1']-fl['g5F1']+fl['g6F1']+fl['g7F1']-2*(4*EG*I8)-g9F1-g10F1-g11-g12)
for lab,p in (("paper",Cp),("opt",P)):
    Cm=Cmax(p); print("%s params: F->1 combinatorial ceiling C=%.4f => a*_min=%.4f (need C=%.4f for a=1.6)"%(lab,Cm,1+math.exp(-Cm/32),32*math.log((1-0.375)/0.375)))
# thresholds for various a
print("\nC_struct needed (a=1+e^{-C/32}):")
for a in (1.9,1.894,1.88,1.85,1.8,1.7,1.6):
    C=32*math.log(1/(a-1)); print("  a=%.3f -> C=%.4f"%(a,C))
