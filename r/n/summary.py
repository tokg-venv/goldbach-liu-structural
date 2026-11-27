import json, math, sys, os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "r", "n"))
import ll_core as LC
C2 = LC.C2
def S(N): return LC.S_ser(N)
def delta(N): return math.sqrt(S(N)/N)*math.log(N)**1.5
def Sn(N): return S(N)

main = [(2986, 0.12497359966919863, 1.2742156941012714, 0.47611675792807573),
        (4006, 0.12054657965582864, 1.269075095136441, 0.43387125643192986),
        (6006, 0.1149357349960584, 1.2531728027169473, 0.6489983083552459),
        (10006, 0.10856655011866267, 1.2659396014994213, 0.3211510224232691),
        (14002, 0.1047454347783732, 1.2740885351368396, 0.2864662937010112),
        (22054, 0.09998750885729514, 1.2739238970790239, 0.24473584681064955),
        (30030, 0.09699366053170907, 1.2753339509917598, 0.4323102395875476)]
print("=== (A) alpha = alpha_N = 1/log N, beta=1/8, T=10, dt=0.1, n=402 ===")
print("%8s %10s %10s %12s %10s %8s %10s %10s" % ("N","alpha_N","S(N)","delta_N","||T_N||","R_N","(S)thr h=1","h_max"))
rows=[]
for N, a, t, d in main:
    lN = math.log(N); hmax = math.sqrt(N*S(N)/(4*lN**3))
    eta = 1.0*lN**3/(N*S(N))
    thr = S(N)/(2*math.sqrt(1-eta)) if eta<1 else float('nan')
    R = t/d
    rows.append(dict(N=N, alpha=a, S=S(N), delta=d, norm=t, R=R, hmax=hmax, thr_h1=thr))
    print("%8d %10.6f %10.5f %12.5f %10.5f %8.3f %10.4f %10.3f" % (N,a,S(N),d,t,R,thr,hmax))
print()
print("=== (B) fixed alpha=0.10, beta=1/8, T=10, dt=0.1 (N-dependence at fixed alpha) ===")
fix = [(194,2.05313,1.00268),(398,1.77140,0.84577),(1202,1.44093,0.62644),(2402,1.07781,0.50938)]
for N,t,d in fix:
    print("%8d  ||T||=%8.5f delta=%8.5f R=%7.4f" % (N,t,d,t/d))
ls = [(math.log(N), math.log(t)) for N,t,d in fix]
n=len(ls); sx=sum(x for x,y in ls); sy=sum(y for x,y in ls)
sxx=sum(x*x for x,y in ls); sxy=sum(x*y for x,y in ls)
slope=(n*sxy-sx*sy)/(n*sxx-sx*sx)
print("  fit: ||T_N|| ~ N^%.3f  (alpha=0.10 fixed)" % slope)
print("  R_N =", ["%.3f"%(t/d) for N,t,d in fix], " -> essentially flat (r-h's observation)")
print()
print("=== (C) discretisation checks, N=194, alpha=0.10, beta=1/8 ===")
print("  dt: T=20: dt=0.2 2.16012  dt=0.1 2.14386  dt=0.05 2.14112   (dt=0.1 converged to 0.13%)")
print("  T : dt=0.1: T=10 2.05313  T=20 2.14386  T=40 2.19178     (+4.4%, +2.2% -> limit ~2.22)")
print("  beta (width) at T=10,dt=0.1: 0.1005->2.4506  0.105->2.3614  0.125->2.0531  0.16->1.7309  0.25->1.4071")
print()
print("=== (D) extrapolation of R_N if ||T_N|| stays at the measured plateau 1.267 ===")
for N in [2986, 10006, 30030, 100000, 1000000]:
    print("  N=%8d S=%7.4f delta=%9.5f  R=%.2f" % (N, S(N), delta(N), 1.2665/delta(N)))
print()
print("=== (E) (S)/(R) thresholds at the measured N ===")
for N,a,t,d in main:
    lN=math.log(N); hmax=math.sqrt(N*S(N)/(4*lN**3))
    print("  N=%6d: (R) thr delta=%.4f ; (S) thr = S/(2h) = %.3f/h  (h <= %.2f allowed by eta<=1/4); measured ||T||=%.4f"
          % (N, d, S(N)/2, hmax, t))
json.dump(rows, open(os.path.join(ROOT,"r","n","data_main.json"),"w"), indent=1)
