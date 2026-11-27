"""correct primitive-character model: orthogonality is mod p=97 over ALL n (even allowed).
Compare P_prim with model_p = D_all + cross(mod 97, all prime powers)."""
import numpy as np, math, json, sys, os, time
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0,ROOT)
import ll_core as L
N=194; p=97; PHI=p-1

def lam_table(nmax):
    Lam=np.zeros(nmax+1)
    for q in L.primes_upto(nmax):
        pk,lq=q,math.log(q)
        while pk<=nmax: Lam[pk]=lq; pk*=q
    return Lam

class Grid:
    def __init__(self,alpha=0.06,beta=0.125,T=10.0):
        self.alpha,self.beta,self.T=alpha,beta,T; self.dt=alpha/2.0
        self.ts=np.arange(-T,T+self.dt/2,self.dt); self.sig=(alpha,beta)

def make_h(gr,w0=1.0):
    g=np.exp(-(gr.ts/w0)**2); h=[g,g]
    nrm=math.sqrt(gr.dt*sum(np.sum(np.abs(x)**2) for x in h)); return [x/nrm for x in h]

def Hv(gr,h,ns):
    ln=np.log(ns.astype(float)); out=np.zeros(len(ns),complex)
    for a,sig in enumerate(gr.sig):
        fac=np.conj(h[a])/(1+sig+1j*gr.ts)
        out+=ns.astype(float)**(-sig)*np.trapezoid(np.exp(-1j*np.outer(ln,gr.ts))*fac[None,:],gr.ts,axis=1)
    return out

def P_prim(gr,h):
    CHI,js=L.char_table(p); A=np.zeros(len(js),complex); dt=gr.dt
    for a,sig in enumerate(gr.sig):
        for i,t in enumerate(gr.ts):
            if h[a][i]==0: continue
            A+=dt*np.conj(h[a][i])*L.g_chi(sig+1j*t,p,CHI)/(1+sig+1j*t)
    return float(2.0/PHI*np.sum(np.abs(A)**2))

def model_p(gr,h,nmax=3000,modulus=p):
    Lam=lam_table(nmax); ns=np.arange(2,nmax+1); lam=Lam[2:]
    keep=lam>0; nsk,lamk=ns[keep],lam[keep]
    H=Hv(gr,h,nsk); a=(lamk/np.sqrt(nsk))*H; idx={int(n):i for i,n in enumerate(nsk)}
    Dp=float(np.sum(np.abs(a)**2)); ce=0j; co=0j; nce=nco=0
    for i,m in enumerate(nsk):
        for k in range(1, nmax//modulus+2):
            t1=m-k*modulus
            if t1 in idx: ce+=a[i]*np.conj(a[idx[t1]]); nce+=1
            t2=k*modulus-m
            if t2 in idx: co+=a[i]*np.conj(a[idx[t2]]); nco+=1
    return dict(D_all=Dp,cross_eq=2*float(ce.real),cross_opp=-float(co.real),
                model=Dp+2*float(ce.real)-float(co.real),nce=nce,nco=nco)

if __name__=="__main__":
    gr=Grid(); h=make_h(gr)
    P=P_prim(gr,h); mp=model_p(gr,h); mg=model_p(gr,h,modulus=194)
    # gcd-restricted model (paper)
    Lam=lam_table(3000); ns=np.arange(2,3001); lam=Lam[2:]
    keep=(lam>0)&(np.gcd(ns,N)==1); nsk,lamk=ns[keep],lam[keep]
    H=Hv(gr,h,nsk); a=(lamk/np.sqrt(nsk))*H; idx={int(n):i for i,n in enumerate(nsk)}
    Dn=float(np.sum(np.abs(a)**2)); ce=0j; co=0j
    for i,m in enumerate(nsk):
        for k in range(1,17):
            t1=m-k*194
            if t1 in idx: ce+=a[i]*np.conj(a[idx[t1]])
            t2=k*194-m
            if t2 in idx: co+=a[i]*np.conj(a[idx[t2]])
    cross_gcd=2*float(ce.real)-float(co.real)
    out=dict(P_prim=P,model_mod97_all=mp,model_mod194_all=mg,D_gcd=Dn,cross_gcd=cross_gcd,
             model_gcd=Dn+cross_gcd,
             R_prim_correct=P-mp['model'],R_prim_oldwrong=P-mg['model'],
             Z_paper=mp['model']-Dn if False else Dn+cross_gcd-Dn)
    print(json.dumps(out,indent=1,default=float))
    json.dump(out,open(os.path.join(ROOT,'rig','s2','model_cross_p.json'),'w'),indent=1,default=float)
