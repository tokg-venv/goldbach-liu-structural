
"""h3/joint_lib.py -- joint (b,g) supremum of the matrix-element identity: FEM + generalised SVD.
Dirichlet boundary nodes are eliminated; matrices are symmetric tridiagonal in banded storage.
"""
import numpy as np, math
from scipy.linalg import cholesky_banded, solve_banded
from scipy.sparse import coo_matrix

C2 = 0.6601618158468696

def sieve_Lambda(n):
    n=int(n); spf=np.arange(n+1,dtype=np.int64)
    for i in range(2,int(n**0.5)+1):
        if spf[i]==i:
            for j in range(i*i,n+1,i):
                if spf[j]==j: spf[j]=i
    Lam=np.zeros(n+1)
    for i in range(2,n+1):
        p=int(spf[i]); x=i
        while x%p==0: x//=p
        if x==1: Lam[i]=math.log(p)
    return Lam

def S_sing(N):
    s=2.0*C2; x=N; p=3
    while p*p<=x:
        if x%p==0:
            s*=(p-1.0)/(p-2.0)
            while x%p==0: x//=p
        p+=2
    if x>2: s*=(x-1.0)/(x-2.0)
    return s

def delta_N(N): return math.sqrt(S_sing(N)/N)*math.log(N)**1.5

# ---------------- grids
def b_nodes(N):
    R=math.floor(0.1*N)-1.0
    nodes=list(np.array([0.10,0.20,0.35,0.50,0.70]))
    nodes+=list(np.arange(1.0,20.0+1e-9,0.5))
    nodes+=list(np.arange(21.0,R+1e-9,1.0))
    return np.array(nodes,float),R

def psi_nodes(a_g,b_g,nmid=4001,nside=201):
    return np.concatenate([np.linspace(a_g,0.9,nside,endpoint=False),
                           np.linspace(0.9,1.1,nmid,endpoint=False),
                           np.linspace(1.1,b_g,nside)])

def dof_map(nodes):
    n=len(nodes); dof=-np.ones(n,dtype=int); dof[1:n-1]=np.arange(n-2); return dof

# ---------------- energies
def kappa_fun(m,N,al,be): return m**(2*al)/(1.0+m**(-2*(be-al)))
def W_fun(u,N,al,be):
    Nu=N*u; D=be-al
    return Nu**(2*al)/(1.0+Nu**(-2*D))*u**3

def build_Mb(nodes,N,al,be,ngq=8):
    dof=dof_map(nodes); nd=len(nodes)-2; ab=np.zeros((2,nd))
    xg,wg=np.polynomial.legendre.leggauss(ngq); c=1.0/(2*math.pi*N)
    for e in range(len(nodes)-1):
        h=nodes[e+1]-nodes[e]; t=(xg+1.0)/2.0
        m=nodes[e]+h*t; wt=h*wg/2.0
        kap=kappa_fun(m,N,al,be)
        v0=(1.0-t)/2.0+m/h; v1=t/2.0-m/h
        m00=c*np.sum(wt*kap*v0*v0); m11=c*np.sum(wt*kap*v1*v1); m01=c*np.sum(wt*kap*v0*v1)
        i0,i1=dof[e],dof[e+1]
        if i0>=0: ab[0,i0]+=m00
        if i1>=0: ab[0,i1]+=m11
        if i0>=0 and i1>=0: ab[1,i0]=m01
    return ab,dof

def build_Mg(un,N,al,be,ngq=8):
    dof=dof_map(un); nd=len(un)-2; ab=np.zeros((2,nd))
    xg,wg=np.polynomial.legendre.leggauss(ngq)
    for e in range(len(un)-1):
        h=un[e+1]-un[e]; t=(xg+1.0)/2.0
        u=un[e]+h*t; wt=h*wg/2.0
        s=np.sum(wt*W_fun(u,N,al,be))/(2*math.pi*h*h)
        i0,i1=dof[e],dof[e+1]
        if i0>=0: ab[0,i0]+=s
        if i1>=0: ab[0,i1]+=s
        if i0>=0 and i1>=0: ab[1,i0]=-s
    return ab,dof

def pweights(nodes,dof,p):
    """P1 nodal weights at point p: list of (dof,weight), Dirichlet nodes dropped."""
    n=len(nodes); j=int(np.searchsorted(nodes,p))-1
    j=min(max(j,0),n-2); h=nodes[j+1]-nodes[j]; t=(p-nodes[j])/h
    out=[]
    if dof[j]>=0: out.append((dof[j],1.0-t))
    if dof[j+1]>=0: out.append((dof[j+1],t))
    return out

def build_C(N,nodes_b,un,Lam,S,ngq=3,arith_only=False,model_only=False):
    dof_b=dof_map(nodes_b); dof_g=dof_map(un)
    nb=len(nodes_b)-2; ng=len(un)-2; R=nodes_b[-1]
    rows=[];cols=[];vals=[]
    if not model_only:
        for m in range(2,int(R)):
            if math.gcd(m,N)!=1: continue
            lm=Lam[m]
            if lm==0.0: continue
            i=int(np.searchsorted(nodes_b,float(m)))
            if i>=len(nodes_b) or abs(nodes_b[i]-m)>1e-9: continue
            ib=dof_b[i]
            if ib<0: continue
            dp=Lam[N+m]; dm=Lam[N-m]
            if dp!=0.0:
                p=1.0+m/N; gam=lm*dp*math.sqrt(p)/N
                for j,w in pweights(un,dof_g,p): rows.append(ib);cols.append(j);vals.append(gam*w)
            if dm!=0.0:
                p=1.0-m/N; gam=-lm*dm*math.sqrt(p)/N
                for j,w in pweights(un,dof_g,p): rows.append(ib);cols.append(j);vals.append(gam*w)
    if not arith_only:
        xg,wg=np.polynomial.legendre.leggauss(ngq); coef=-S/N
        for e in range(len(nodes_b)-1):
            h=nodes_b[e+1]-nodes_b[e]; t=(xg+1.0)/2.0
            w=nodes_b[e]+h*t; wt=h*wg/2.0
            for q in range(ngq):
                base=coef*wt[q]
                bw=[(dof_b[e],1.0-t[q]),(dof_b[e+1],t[q])]
                for jb,wb in bw:
                    if jb<0 or wb==0.0: continue
                    for u,sgn in ((1.0+w[q]/N,1.0),(1.0-w[q]/N,-1.0)):
                        v=base*wb*sgn*math.sqrt(u)
                        for jg,wg_ in pweights(un,dof_g,u):
                            rows.append(jb);cols.append(jg);vals.append(v*wg_)
    return coo_matrix((vals,(rows,cols)),shape=(nb,ng)).tocsr()

# ---------------- banded SPD solve
def band_L(ab):
    L=cholesky_banded(ab,lower=True)
    # scipy banded convention: ab[u+i-j,j]=A[i,j]; for upper (u=1): ab[0]=superdiag(ab[0,0] unused), ab[1]=diag
    LT=np.vstack([np.concatenate([[0.0],L[1][:-1]]), L[0]])
    return L,LT
def band_solve(ab,x):
    L,LT=band_L(ab)
    y=solve_banded((1,0),L,x); return solve_banded((0,1),LT,y)

def band_mv(ab,x):
    if x.ndim==1:
        y=ab[0]*x; y[:-1]+=ab[1][:-1]*x[1:]; y[1:]+=ab[1][:-1]*x[:-1]; return y
    y=ab[0][:,None]*x; y[:-1,:]+=ab[1][:-1,None]*x[1:,:]; y[1:,:]+=ab[1][:-1,None]*x[:-1,:]; return y

def joint_sup(C,Mb_ab,Mg_ab,k=6,iters=250,seed=0,tol=1e-10):
    nb,ng=C.shape; Ct=C.T.tocsr()
    Lb,LbT=band_L(Mb_ab); Lg,LgT=band_L(Mg_ab)
    def Mb_inv(x):
        return solve_banded((0,1),LbT,solve_banded((1,0),Lb,x))
    def Mg_inv(x):
        return solve_banded((0,1),LgT,solve_banded((1,0),Lg,x))
    def orth(Y):
        Bm=Y.T@Mg_inv(Y); Lc=np.linalg.cholesky(0.5*(Bm+Bm.T))
        return np.linalg.solve(Lc,Y.T).T
    rng=np.random.default_rng(seed)
    Q=orth(rng.standard_normal((ng,k)))
    lam=None; lam_old=None
    for it in range(iters):
        V=Mb_inv(C@Q); Z0=Ct@V; Y=Mg_inv(Z0)
        Bm=Z0.T@Y; Lc=np.linalg.cholesky(0.5*(Bm+Bm.T)); Qn=np.linalg.solve(Lc,Y.T).T
        Vn=Mb_inv(C@Qn); Zn=Ct@Vn
        T=Qn.T@Zn; lam=np.linalg.eigvalsh(0.5*(T+T.T)); Q=Qn
        if lam_old is not None and np.max(np.abs(lam-lam_old))<tol*max(1.0,abs(lam[-1])):
            break
        lam_old=lam.copy()
    lam,V=np.linalg.eigh(0.5*(T+T.T))
    return lam,Q@V,it+1