"""h7/smooth_test.py -- 用"光滑显式 (f,g)"直接对拍 h5 的一般 (f,g) 恒等式.
LHS = <T_N v_g, v_f> 由 h4 修正算子矩阵 M 直接算 (h4 build_T);
RHS = Theta_P - Theta_K (h5 恒等式右端, 全部 l>=1 原子类 / k=1..Kmax 模型项).
光滑紧支撑 f,g => psi 为 C_c^infty => h 快速衰减, T 窗口截断可忽略.
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h4", ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
import eig_diag as ED
exec(open(ROOT+'/h7/lib2.py').read())

def bump(u,a,b):
    if not (a < u < b): return 0.0, 0.0
    s=(u-a)/(b-a); p=s*(1-s)
    val=math.exp(-1.0/p)
    dval=val*(1.0-2*s)/(p*p)/(b-a)
    return val, dval

def make_fg(kind):
    if kind=="A":  # f on (0.02,0.10), g on (0.11,2.5)  => bf+bg=2.6, Kmax=2
        return (lambda u: bump(u,0.02,0.100)), (lambda u: bump(u,0.11,2.50))
    raise ValueError

def psi_of(w, wa, wb, N, al, be, taus):
    out=np.zeros(len(taus))
    for i,tau in enumerate(taus):
        u=math.exp(-tau)/N
        val,dval=w(u)
        if val==0.0 and dval==0.0: continue
        V=math.sqrt(u)*(val/2.0-u*dval)
        wH=math.exp(2*al*tau)+math.exp(2*be*tau)
        out[i]=V/(math.sqrt(2*math.pi)*wH)
    return out

def h_at(psi, taus, sigma, ts):
    W=np.exp(sigma*taus)*psi
    E=np.exp(1j*np.outer(ts,taus))
    return (E@W)*(taus[1]-taus[0])/math.sqrt(2*math.pi)

def norm_psi(psi,taus,al,be):
    wH=np.exp(2*al*taus)+np.exp(2*be*taus)
    return float(np.trapezoid(np.abs(psi)**2*wH,taus))

def run(N=2986, kind="A", T=10.0, dt=0.1, ntau=None, verbose=True):
    al=1.0/math.log(N); be=0.125
    f, g = make_fg(kind)
    fa, fb = (0.02,0.100); ga, gb = (0.11,2.50)
    # tau grids
    def tg(lo_u,hi_u,pad=0.5,h=0.002):
        lo=-math.log(N*hi_u); hi=-math.log(N*lo_u)
        return np.arange(lo-pad,hi+pad,h)
    tf=tg(fa,fb); tg_=tg(ga,gb)
    psif=psi_of(f,fa,fb,N,al,be,tf); psig=psi_of(g,ga,gb,N,al,be,tg_)
    nvf=norm_psi(psif,tf,al,be); nvg=norm_psi(psig,tg_,al,be)
    # --- RHS
    bf=fb; bg=gb; Kmax=int(math.ceil(bf+bg-1e-12))-1
    Lam=sieve_Lambda(int(bg*N)+10)
    ThetaP=0.0
    for m in range(2,int(bf*N)+1):
        if math.gcd(m,N)!=1: continue
        lm=Lam[m]
        if lm==0.0: continue
        fv,_=f(m/N)
        if fv==0.0: continue
        for l in range(1,int(math.floor(bg))+2):
            n=m+l*N
            if n>bg*N: break
            if n<ga*N: continue
            ln=Lam[n]
            if ln==0.0: continue
            gv,_=g(n/N)
            if gv==0.0: continue
            ThetaP += lm*ln*fv*gv
        for l in range(1,int(math.floor(bg))+2):
            n=l*N-m
            if n<=0: continue
            if n>bg*N: break
            if n<ga*N: continue
            ln=Lam[n]
            if ln==0.0: continue
            gv,_=g(n/N)
            if gv==0.0: continue
            ThetaP -= lm*ln*fv*gv
    ThetaP/=N
    ThetaK=0.0
    us=np.linspace(fa,fb,4001)
    fvals=np.array([f(u)[0] for u in us])
    for k in range(1,Kmax+1):
        Sk=S_sing(k*N)
        J=0.0
        for i,u in enumerate(us):
            g1=g(u+k)[0]; g2=g(k-u)[0]
            J += fvals[i]*(g1-g2)
        J *= (us[1]-us[0])
        ThetaK += Sk*J
    rhs=ThetaP-ThetaK
    # --- LHS via M
    M,ts,_,_=ED.build_T(N,dt,T,be)
    nt=len(ts)
    xf=np.concatenate([h_at(psif,tf,al,ts),h_at(psif,tf,be,ts)])
    xg=np.concatenate([h_at(psig,tg_,al,ts),h_at(psig,tg_,be,ts)])
    bil=complex(xf.conj()@(M@xg))
    nxf=float(np.linalg.norm(xf)); nxg=float(np.linalg.norm(xg))
    Q_direct=abs(bil)/(nxf*nxg)          # = true normalized bilinear (see report derivation)
    Q_rhs=abs(rhs)/(math.sqrt(nvf)*math.sqrt(nvg))
    out=dict(N=N,kind=kind,T=T,dt=dt,Kmax=Kmax,
             ThetaP=ThetaP,ThetaK=ThetaK,rhs=rhs,
             norm_f=math.sqrt(nvf),norm_g=math.sqrt(nvg),
             l2norm_f=nxf,l2norm_g=nxg,
             bil_abs=abs(bil),Q_direct=Q_direct,Q_rhs=Q_rhs,
             ratio_Qrhs_Qdir=(Q_rhs/Q_direct if Q_direct else None))
    if verbose: print(json.dumps(out,indent=1))
    return out

if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 2986
    T=float(sys.argv[2]) if len(sys.argv)>2 else 10.0
    dt=float(sys.argv[3]) if len(sys.argv)>3 else 0.1
    run(N,"A",T,dt)
