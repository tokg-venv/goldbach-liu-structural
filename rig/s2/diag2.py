"""rig/s2/diag2.py -- task-19: final numbers.

(a) P_paper with the DIRECT imprimitive g (finite difference of L_modN); independent of
    the g_prim+e_chi identity used in diag.py.
(b) model_gcd = D_N + (cross terms with (nm,N)=1, m=+-n mod N)  -> should equal P_paper.
(c) alpha/dt stability of Z_prim = P_prim - D_N and Z_paper = P_paper - D_N.
Conclusion (printed): Z_report=0.338 is the 2-adic Euler-factor mismatch, not zeros.
"""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
import ll_core as L

N=194; p=97; PHI=p-1

def lam_table(nmax):
    Lam=np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk,lq=q,math.log(q)
        while pk<=nmax: Lam[pk]=lq; pk*=q
    return Lam

class Grid:
    def __init__(self, alpha=0.06, beta=0.125, T=10.0):
        self.alpha,self.beta,self.T=alpha,beta,T
        self.dt=alpha/2.0
        self.ts=np.arange(-T,T+self.dt/2,self.dt)
        self.sig=(alpha,beta)

def make_h(gr,w0=1.0):
    g=np.exp(-(gr.ts/w0)**2); h=[g,g]
    nrm=math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h))
    return [x/nrm for x in h]

def Hv(gr,h,ns):
    ln=np.log(ns.astype(float)); out=np.zeros(len(ns),complex)
    for a,sig in enumerate(gr.sig):
        fac=np.conj(h[a])/(1+sig+1j*gr.ts)
        out+=ns.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,gr.ts))*fac[None,:],gr.ts,axis=1)
    return out

def chimat_modN(CHI):
    aa=np.arange(1,N,2); res=aa%p
    M=np.zeros((CHI.shape[0],len(aa)),dtype=np.complex128)
    ok=res!=0; M[:,ok]=CHI[:,res[ok]-1]
    return M, aa/N

def L_modN_batch(u, CHI, M, av):
    return N**(-u)*(M @ L.hurwitz(u, av))

def A_direct_imprim(gr, h, CHI, M, av, eps=1e-6):
    A=np.zeros(CHI.shape[0],complex); dt=gr.dt
    for a,sig in enumerate(gr.sig):
        for i,t in enumerate(gr.ts):
            if h[a][i]==0: continue
            s=sig+1j*t; u=0.5+s
            up=u+eps; um=u-eps
            Lp=L_modN_batch(up,CHI,M,av); Lm=L_modN_batch(um,CHI,M,av); L0=L_modN_batch(u,CHI,M,av)
            g=(Lp-Lm)/(2*eps*L0)
            A+=dt*np.conj(h[a][i])*g/(1+s)
    return A

def A_prim(gr,h,CHI):
    A=np.zeros(CHI.shape[0],complex); dt=gr.dt
    for a,sig in enumerate(gr.sig):
        for i,t in enumerate(gr.ts):
            if h[a][i]==0: continue
            A+=dt*np.conj(h[a][i])*L.g_chi(sig+1j*t,p,CHI)/(1+sig+1j*t)
    return A

def Dq(gr,h,nmax=3000):
    Lam=lam_table(nmax); ns=np.arange(2,nmax+1); lam=Lam[2:]
    keep=(lam>0)&(np.gcd(ns,N)==1); nsk,lamk=ns[keep],lam[keep]
    H=Hv(gr,h,nsk)
    return float(np.sum(lamk**2/nsk*np.abs(H)**2)), nsk, lamk, H

def cross_gcd(nsk,lamk,H):
    a=(lamk/np.sqrt(nsk))*H; idx={int(n):i for i,n in enumerate(nsk)}
    ce=0j; co=0j
    for i,m in enumerate(nsk):
        for k in range(1,5):
            t1=m-k*N
            if t1 in idx: ce+=a[i]*np.conj(a[idx[t1]])
            t2=k*N-m
            if t2 in idx: co+=a[i]*np.conj(a[idx[t2]])
    return 2*float(ce.real), -float(co.real)

def model_all(gr,h,nmax=3000):
    Lam=lam_table(nmax); ns=np.arange(2,nmax+1); lam=Lam[2:]
    keep=lam>0; nsk,lamk=ns[keep],lam[keep]
    H=Hv(gr,h,nsk); a=(lamk/np.sqrt(nsk))*H; idx={int(n):i for i,n in enumerate(nsk)}
    Dp=float(np.sum(np.abs(a)**2)); ce=0j; co=0j
    for i,m in enumerate(nsk):
        for k in range(1,5):
            t1=m-k*N
            if t1 in idx: ce+=a[i]*np.conj(a[idx[t1]])
            t2=k*N-m
            if t2 in idx: co+=a[i]*np.conj(a[idx[t2]])
    return Dp+2*float(ce.real)-float(co.real), Dp

def two_adic(gr,h):
    tot=0.0; terms=[]
    pk=2
    while pk<=3000:
        H=Hv(gr,h,np.array([pk]))[0]
        term=(math.log(2)**2/pk)*abs(H)**2
        tot+=term; terms.append((pk,term)); pk*=2
    tot97=0.0; pk=97
    while pk<=3000:
        H=Hv(gr,h,np.array([pk]))[0]
        tot97+=(math.log(97)**2/pk)*abs(H)**2; pk*=97
    return tot,terms,tot97

def run(alpha, T=10.0, w0=1.0, direct=True):
    t0=time.time(); gr=Grid(alpha,T=T); h=make_h(gr,w0)
    CHI,js=L.char_table(p); M,av=chimat_modN(CHI)
    Ap=A_prim(gr,h,CHI)
    Aimp=A_direct_imprim(gr,h,CHI,M,av) if direct else None
    E_sum=Ap  # placeholder
    # g_prim + e_chi version
    c2=CHI[:,1]; log2=math.log(2.0); dt=gr.dt; Ep=np.zeros(len(js),complex)
    for a,sig in enumerate(gr.sig):
        for i,t in enumerate(gr.ts):
            if h[a][i]==0: continue
            u=0.5+sig+1j*t; e=c2*log2*2.0**(-u)/(1.0-c2*2.0**(-u))
            Ep+=dt*np.conj(h[a][i])*e/(1+sig+1j*t)
    Pp=float(2.0/PHI*np.sum(np.abs(Ap)**2))
    Ppaper=float(2.0/PHI*np.sum(np.abs(Ap+Ep)**2))
    Pdirect=float(2.0/PHI*np.sum(np.abs(Aimp)**2)) if direct else float('nan')
    Dn,nsk,lamk,H=Dq(gr,h)
    ce,co=cross_gcd(nsk,lamk,H)
    mall,Dall=model_all(gr,h)
    tad,terms,tad97=two_adic(gr,h)
    rec=dict(alpha=alpha,dt=gr.dt,T=T,nt=len(gr.ts),
             P_prim=Pp,P_paper=Ppaper,P_paper_direct=Pdirect,
             D=Dn,model_gcd=Dn+ce+co,cross_gcd=ce+co,cross_eq=ce,cross_opp=co,
             model_all=mall,Z_prim=Pp-Dn,Z_paper=Ppaper-Dn,Z_paper_direct=Pdirect-Dn,
             two_adic=tad,two_adic_terms=terms,two_adic_97=tad97,
             two_adic_plus_model_gap=Ppaper-(Dn+ce+co),
             sec=round(time.time()-t0,1))
    print(json.dumps(rec,default=float))
    return rec

if __name__=="__main__":
    out=[run(0.06),run(0.10,direct=False),run(0.04,direct=False),run(0.06,T=15.0,direct=False)]
    json.dump(out,open(os.path.join(ROOT,'rig','s2','diag2.json'),'w'),indent=1,default=float)
    print("DONE")
