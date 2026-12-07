"""h2/d/opt_g.py -- GENERAL-g optimisation of the matrix-element identity (task-47).

Exact identity (s/d report; from r/rw/a Theorem 4.7 chain, given GRH(N)+Li-Liu black boxes):
  <T_N v_g,v_f> = (1/N) sum_{(m,N)=1} Lam(m)b(m)[g(1+m/N)Lam(N+m) - g(1-m/N)Lam(N-m)] - S(N)J(g)
  J(g) = (1/N) Int b(w)[g(1+w/N)-g(1-w/N)]dw,   f(u)=b(Nu).
Valid for b in C_c^inf(0,N/10), g in C_c^inf(a,b) with 2M/N < a, b < 19/10 (=> J(k)=0, k>=2).

Norm (exact): ||v_g||^2 = (1/2pi) Int W(u)|psi'(u)|^2 du, psi=g/sqrt(u), W=(Nu)^{2a}u^3/(1+(Nu)^{-2D}).

Fix b.  sup over ALL admissible g (H^1_0(a,b), J=0) of |<Tv_g,v_f>|/(||v_f||||v_g||)
= sqrt(2pi [a^T K a - (a^T K bb)^2/(bb^T K bb)]) / ||v_f||,
K = Green kernel of -d/du(W d/du) on (a,b); a_i=alpha_i sqrt(p_i) (arithmetic sources),
bb_j=beta_j sqrt(q_j) (J sources).  Exact, not just a lower bound.
Cross-checked against direct finite-element discretisation (h2/d/grid_check.py).
"""
import numpy as np, math, sys, json
from pathlib import Path as _Path
ROOT = str(_Path(__file__).resolve().parents[2])
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
from certify.riesz_f import FFun, bump_b, norm_formula
from scipy.integrate import quad

def sieve_Lambda(n):
    n = int(n); spf = np.arange(n+1, dtype=np.int64)
    for i in range(2, int(n**0.5)+1):
        if spf[i] == i:
            for j in range(i*i, n+1, i):
                if spf[j] == j: spf[j] = i
    Lam = np.zeros(n+1)
    for i in range(2, n+1):
        p = int(spf[i]); x = i
        while x % p == 0: x //= p
        if x == 1: Lam[i] = math.log(p)
    return Lam, spf

C2 = 0.6601618158468696
def S_sing(N):
    s = 2.0*C2; x = N; p = 2
    while p*p <= x:
        if x % p == 0:
            if p > 2: s *= (p-1.0)/(p-2.0)
            while x % p == 0: x //= p
        p += 1
    if x > 2: s *= (x-1.0)/(x-2.0)
    return s

def Wfun(N, alpha, beta):
    D = beta - alpha
    def W(u):
        u = np.asarray(u, float); Nu = N*u
        return (Nu**(2*alpha))/(1.0 + Nu**(-2*D))*u**3
    return W

class Green1D:
    def __init__(self, N, alpha, beta, a, b, ngrid=300001):
        self.a, self.b = a, b
        self.W = Wfun(N, alpha, beta)
        u = np.linspace(a, b, ngrid); f = 1.0/self.W(u)
        H = np.zeros_like(u); H[1:] = np.cumsum(0.5*(f[1:]+f[:-1])*np.diff(u))
        self.hu, self.hv = u, H; self.Htot = H[-1]
    def H(self, x): return np.interp(x, self.hu, self.hv)
    def K(self, U, V):
        U = np.asarray(U, float)[:,None]; V = np.asarray(V, float)[None,:]
        Hmin = self.H(np.minimum(U,V)); Hmax = self.H(np.maximum(U,V))
        return Hmin*(self.Htot - Hmax)/self.Htot

def arithmetic_sources(N, M, Lam, blo=None, bhi=None):
    blo = M if blo is None else blo; bhi = 2*M if bhi is None else bhi
    m_lo, m_hi = int(math.ceil(blo)), int(math.floor(bhi))
    ms = np.arange(m_lo, m_hi+1); bs = bump_b(ms, blo, bhi)
    keep = (np.gcd(ms, N) == 1) & (bs > 0)
    ms, bs = ms[keep], bs[keep]
    lam = Lam[ms]; u1 = 1.0 + ms/N; u2 = 1.0 - ms/N
    P = np.concatenate([u1, u2])
    C = np.concatenate([lam*bs*Lam[N+ms]/N, -lam*bs*Lam[N-ms]/N])
    nz = (C != 0.0)
    return P[nz], C[nz], dict(ms=ms, bs=bs, lam=lam, dp=Lam[N+ms], dm=Lam[N-ms])

def constraint_sources(N, M, ngl=500, blo=None, bhi=None):
    blo = M if blo is None else blo; bhi = 2*M if bhi is None else bhi
    x, wq = np.polynomial.legendre.leggauss(ngl)
    cc = 0.5*blo + 0.5*bhi; hw = 0.5*(bhi-blo)
    wg = hw*x + cc; wt = hw*wq
    bw = bump_b(wg, blo, bhi)
    Qp = np.concatenate([1.0 + wg/N, 1.0 - wg/N])
    Cq = np.concatenate([bw*wt/N, -bw*wt/N])
    nz = (Cq != 0.0)
    return Qp[nz], Cq[nz]

def q_opt(N, M, alpha, beta, a, b, Lam, ngrid=300001, ngl=500, blo=None, bhi=None):
    blo = M if blo is None else blo; bhi = 2*M if bhi is None else bhi
    P, C, dat = arithmetic_sources(N, M, Lam, blo, bhi)
    Qp, Cq = constraint_sources(N, M, ngl, blo, bhi)
    G = Green1D(N, alpha, beta, a, b, ngrid=ngrid)
    aa = C*np.sqrt(P); bb = Cq*np.sqrt(Qp)
    Kaa = G.K(P, P); Kab = G.K(P, Qp); Kbb = G.K(Qp, Qp)
    v = float(aa @ Kaa @ aa); cross = float(aa @ Kab @ bb); jj = float(bb @ Kbb @ bb)
    val = v - cross**2/jj
    nf2 = norm_formula(FFun(N, blo, bhi), N, alpha, beta)
    return dict(Q=math.sqrt(2*math.pi*val)/math.sqrt(nf2), val=val, v=v, cross=cross, jj=jj,
                nf=math.sqrt(nf2), natoms=int(len(P)//2), P=P, C=C, Qp=Qp, Cq=Cq, G=G,
                aa=aa, bb=bb, Kab=Kab, Kbb=Kbb)

# ---------------- S1 (Hexagon) profile, correctly normalised ----------------
def make_step(p):
    xg = np.linspace(0.0, 1.0, 8001); f = (xg*(1.0-xg))**p
    F = np.concatenate([[0.0], np.cumsum(0.5*(f[1:]+f[:-1])*np.diff(xg))])
    norm = F[-1]; F = F/norm; f = f/norm
    def S(x, deriv=False):
        x = np.asarray(x, float)
        return np.interp(x, xg, f if deriv else F)
    return S
S1 = make_step(1)

class Profile:
    def __init__(self, LO0=0.8, LO1=0.9, HI0=1.1, HI1=1.2, up=S1):
        self.LO0,self.LO1,self.HI0,self.HI1,self.up = LO0,LO1,HI0,HI1,up
    def gd(self, u):
        u=np.asarray(u,float); g=np.zeros_like(u); d=np.zeros_like(u)
        m=(u>self.LO0)&(u<self.LO1)
        if np.any(m):
            x=(u[m]-self.LO0)/(self.LO1-self.LO0)
            g[m]=self.up(x); d[m]=self.up(x,deriv=True)/(self.LO1-self.LO0)
        m=(u>=self.LO1)&(u<=self.HI0); g[m]=1.0
        m=(u>self.HI0)&(u<self.HI1)
        if np.any(m):
            x=(u[m]-self.HI0)/(self.HI1-self.HI0)
            g[m]=1.0-self.up(x); d[m]=-self.up(x,deriv=True)/(self.HI1-self.HI0)
        return g,d
    def g(self,u): return self.gd(u)[0]
    def dg(self,u): return self.gd(u)[1]
    def f(self,u): return self.gd(u)[0]
    def fd(self,u): return self.gd(u)[1]
    def supp_u(self): return self.LO0,self.HI1
    def supp_tau(self,N):
        lo,hi=self.supp_u(); return -math.log(N*hi),-math.log(N*lo)

def q_given(N, M, alpha, beta, gfun, Lam, a0=None, a1=None, blo=None, bhi=None):
    P, C, dat = arithmetic_sources(N, M, Lam, blo, bhi)
    A = float(np.sum(C*gfun.g(P)))
    nf2 = norm_formula(FFun(N, M if blo is None else blo, 2*M if bhi is None else bhi), N, alpha, beta)
    ng2 = norm_formula(gfun, N, alpha, beta)
    Qp,Cq = constraint_sources(N,M,blo=blo,bhi=bhi)
    J = float(np.sum(Cq*gfun.g(Qp)))
    return dict(A=A, nf=math.sqrt(nf2), ng=math.sqrt(ng2), Q=abs(A)/(math.sqrt(nf2*ng2)), J=J)

def q_given_b(N, a0m, a1m, alpha, beta, gfun, Lam):
    """for the rig/r2 setup: b supported in [a0m,a1m] (m units), g arbitrary."""
    M=(a0m+a1m)/2.0
    P, C, dat = arithmetic_sources(N, M, Lam)   # helper builds bump over [M,2M]; fix below
    m_lo, m_hi = int(math.ceil(a0m)), int(math.floor(a1m))
    ms = np.arange(m_lo, m_hi+1); bs = bump_b(ms, a0m, a1m)
    keep = (np.gcd(ms, N) == 1) & (bs > 0); ms,bs = ms[keep],bs[keep]
    u1 = 1.0+ms/N; u2 = 1.0-ms/N
    P = np.concatenate([u1,u2])
    C = np.concatenate([Lam[ms]*bs*Lam[N+ms]/N, -Lam[ms]*bs*Lam[N-ms]/N])
    nz=(C!=0); P,C=P[nz],C[nz]
    A = float(np.sum(C*gfun.g(P)))
    nf2 = norm_formula(FFun(N,a0m,a1m), N, alpha, beta)
    ng2 = norm_formula(gfun, N, alpha, beta)
    return dict(A=A, nf=math.sqrt(nf2), ng=math.sqrt(ng2), Q=abs(A)/(math.sqrt(nf2*ng2)))

def opt_acc(N, M, alpha, beta, a, b, Lam):
    """optimal g built from Green representers (for independent check)."""
    o = q_opt(N, M, alpha, beta, a, b, Lam)
    G=o['G']; P,C,Qp,Cq = o['P'],o['C'],o['Qp'],o['Cq']
    aa=C*np.sqrt(P); bb=Cq*np.sqrt(Qp); c=o['cross']/o['jj']
    psi = lambda u: G.K(np.atleast_1d(np.asarray(u,float)),P)@aa - c*(G.K(np.atleast_1d(np.asarray(u,float)),Qp)@bb)
    uu=np.linspace(a,b,20001); gv=np.sqrt(uu)*psi(uu)
    # independent arithmetic sum over m
    A=0.0
    m_lo,m_hi=int(math.ceil(M)),int(math.floor(2*M))
    for m in range(m_lo,m_hi+1):
        if math.gcd(m,N)!=1: continue
        bv=float(bump_b(np.array([float(m)]),M,2*M)[0])
        if bv==0: continue
        u1=1+m/N; u2=1-m/N
        A += Lam[m]*bv*(math.sqrt(u1)*psi(u1)[0]*Lam[N+m]-math.sqrt(u2)*psi(u2)[0]*Lam[N-m])/N
    # norm of psi by finite differences
    h=uu[1]-uu[0]; dpsi=np.gradient(psi(uu),h); W=Wfun(N,alpha,beta)
    E=float(np.trapezoid(W(uu)*dpsi**2,uu)/(2*math.pi))
    return dict(Q_formula=o['Q'], A_constructed=A, E_constructed=E,
                Q_constructed=abs(A)/(o['nf']*math.sqrt(E)), nf=o['nf'], Jmax=float(np.max(np.abs(psi(Qp)*np.sqrt(Qp)))))

if __name__=='__main__':
    out={}
    print("=== VALIDATION 1: N=194, alpha=0.06, S1 profile, b in [3,10] (rig/r2) ===")
    Lam194,_=sieve_Lambda(3*194)
    G=Profile()
    r3=q_given_b(194,3.0,10.0,0.06,0.125,G,Lam194)
    r19=q_given_b(194,1.0,9.0,0.06,0.125,G,Lam194)
    print(f"  b[3,10]: A={r3['A']:.10f} (record -B/N=+0.0178539522) nf={r3['nf']:.6f} (0.158228) ng={r3['ng']:.6f} (2.227301) Q={r3['Q']:.6f} (0.0506607)")
    print(f"  b[1,9] : A={r19['A']:.8f} (record 8.52820/194={8.52820/194:.8f}) Q={r19['Q']:.5f} (0.168130)")
    out['validation']=dict(r3_3_10=r3, r3_1_9=r19)

    print()
    print("=== MAIN: b in [M,2M], M=N/20, alpha=1/logN, beta=1/8 ===")
    print("N      atoms   nf      ng_S1   Q_S1      Q_opt[.8,1.2]  Q_opt[wide]  gain_wide/S1")
    rows=[]
    for N in [2986,4006,10006,14002,22054,30030,40026,60060]:
        alpha=1.0/math.log(N); beta=0.125; M=N/20.0
        Lam,_=sieve_Lambda(int(1.2*N)+10)
        hx=q_given(N,M,alpha,beta,Profile(),Lam)
        qr=q_opt(N,M,alpha,beta,0.8,1.2,Lam)
        qw=q_opt(N,M,alpha,beta,0.1005,1.8995,Lam)
        row=dict(N=N,alpha=alpha,natoms=qw['natoms'],nf=hx['nf'],ng_S1=hx['ng'],
                 Q_S1=hx['Q'],Q_opt_restricted=qr['Q'],Q_opt_wide=qw['Q'],
                 gain=qw['Q']/hx['Q'] if hx['Q']>1e-12 else float('nan'))
        rows.append(row)
        print(f"{N:6d} {row['natoms']:5d} {hx['nf']:8.4f} {hx['ng']:8.4f} {hx['Q']:9.5f}  {qr['Q']:11.5f}  {qw['Q']:11.5f}  {row['gain']:8.2f}")
    out['rows']=rows
    delta={2986:0.4761,4006:0.4339,10006:0.3212,14002:0.2865,22054:0.2447,30030:0.4323102395875476}
    Tnorm={2986:0.6210,4006:0.5538,10006:0.3716,14002:0.3382,22054:0.2843,30030:0.3485}
    out['delta']=delta; out['Tnorm']=Tnorm
    print()
    print("N      delta_N  ||T_N||  Q_opt_wide  Q/delta   Q/||T||")
    for r in rows:
        d=delta.get(r['N']); t=Tnorm.get(r['N'])
        if d is None: print(f"{r['N']:6d}   n/a     n/a    {r['Q_opt_wide']:9.5f}"); continue
        print(f"{r['N']:6d} {d:8.4f} {t:8.4f} {r['Q_opt_wide']:10.5f} {r['Q_opt_wide']/d:9.3f} {r['Q_opt_wide']/t:9.3f}")

    print()
    print("=== rig/r2 setup N=194/382, alpha=0.06: is Q_opt an order of magnitude above 0.05-0.17? ===")
    for N in [194,382]:
        Lam,_=sieve_Lambda(3*N)
        b0,b1=3.0,10.0
        M=6.5; al=0.06; be=0.125
        aw=2*b1/N+0.002; bwv=1.899
        qr=q_opt(N,M,al,be,0.8,1.2,Lam,blo=b0,bhi=b1)
        qw=q_opt(N,M,al,be,aw,bwv,Lam,blo=b0,bhi=b1)
        hx=q_given_b(N,b0,b1,al,be,Profile(),Lam)
        print(f"N={N}: Q_S1={hx['Q']:.5f}  Q_opt[.8,1.2]={qr['Q']:.5f}  Q_opt[a={aw:.4f},1.899]={qw['Q']:.5f}  ratio_wide/S1={qw['Q']/hx['Q']:.2f}")
        out[f'rig_N{N}']=dict(Q_S1=hx['Q'],Q_opt_restricted=qr['Q'],Q_opt_wide=qw['Q'],a=aw,b=bwv)

    print()
    print("=== ensemble: log-spaced even N in [3000,60000]; typical size and scaling ===")
    ens=[]
    for N in [int(round(x)) for x in np.exp(np.linspace(np.log(3002),np.log(60000),26))]:
        N=N+(N%2)
        alpha=1.0/math.log(N); M=N/20.0
        Lam,_=sieve_Lambda(int(1.2*N)+10)
        qw=q_opt(N,M,alpha,0.125,0.1005,1.8995,Lam)
        hx=q_given(N,M,alpha,0.125,Profile(),Lam)
        ens.append(dict(N=N,Q_S1=hx['Q'],Q_opt=qw['Q'],atoms=qw['natoms']))
        print(f"  N={N:6d} atoms={qw['natoms']:4d} Q_S1={hx['Q']:.5f} Q_opt={qw['Q']:.5f}")
    out['ensemble']=ens
    qs=np.array([e['Q_opt'] for e in ens]); Ns=np.array([e['N'] for e in ens],float)
    print(f"  Q_opt: median={np.median(qs):.5f} mean={qs.mean():.5f} max={qs.max():.5f} min={qs.min():.5f}")
    A=np.vstack([np.log(Ns),np.ones_like(Ns)]).T
    coef,_,_,_=np.linalg.lstsq(A,np.log(qs),rcond=None)
    print(f"  power-law fit: log Q_opt = {coef[0]:.4f} log N + {coef[1]:.4f}")
    print(f"  logN/sqrtN check: Q_opt*sqrt(N)/logN = {np.round(qs*np.sqrt(Ns)/np.log(Ns),4)}")
    out['ensemble_fit']=float(coef[0])

    print()
    print("=== independent check of the variational formula (construct optimal g, N=30030) ===")
    N=30030; alpha=1.0/math.log(N); M=N/20.0
    Lam,_=sieve_Lambda(int(1.2*N)+10)
    chk=opt_acc(N,M,alpha,0.125,0.1005,1.8995,Lam)
    for k in chk: print(f"  {k}: {chk[k]}")
    out['construct_check']=chk
    with open('h2/d/opt_g_results.json','w') as f: json.dump(out,f,indent=1,default=float)
    print("saved h2/d/opt_g_results.json")
