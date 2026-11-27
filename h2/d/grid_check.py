import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h2/d/opt_g.py').read().split("def validation()")[0])   # reuse helpers up to validation

def grid_max(N,M,alpha,beta,a,b,n=6001):
    Lam,_=sieve_Lambda(int(1.2*N)+10)
    P,C,dat = arithmetic_sources(N,M,Lam)
    Qp,Cq = constraint_sources(N,M)
    u=np.linspace(a,b,n); h=u[1]-u[0]
    W=Wfun(N,alpha,beta)
    # P1 energy matrix
    We=0.5*(W(u[1:])+W(u[:-1]))*h      # int_elem W du
    main=np.zeros(n); off=np.zeros(n)
    for e in range(n-1):
        c=We[e]/(h*h)
        main[e]+=c; main[e+1]+=c; off[e]-=c
    E=(1.0/(2*math.pi))*(np.diag(main)+np.diag(off[:-1],1)+np.diag(off[:-1],-1))
    # linear interpolation weights
    def interp_vec(points, coeffs):
        v=np.zeros(n)
        idx=np.clip(((points-a)/h).astype(int),0,n-2)
        t=(points-u[idx])/h
        for pt,cf,i,tt in zip(points,coeffs,idx,t):
            v[i]+=cf*(1-tt); v[i+1]+=cf*tt
        return v
    A=interp_vec(P, C*np.sqrt(P)); Jv=interp_vec(Qp, Cq*np.sqrt(Qp))
    # Dirichlet: solve reduced system on interior
    Ei=np.linalg.inv(E[1:-1,1:-1])
    ai=A[1:-1]; ji=Jv[1:-1]
    q1=ai@Ei@ai; q2=ai@Ei@ji; q3=ji@Ei@ji
    maxA2=q1-q2*q2/q3
    nf2=norm_formula(FFun(N,M,2*M),N,alpha,beta)
    return math.sqrt(maxA2)/math.sqrt(nf2), math.sqrt(q1)/math.sqrt(nf2), math.sqrt(2*math.pi*(q1-q2*q2/q3))/math.sqrt(nf2)

for N in [30030]:
    alpha=1.0/math.log(N); M=N/20.0
    Lam,_=sieve_Lambda(int(1.2*N)+10)
    o=q_opt(N,M,alpha,0.125,0.8,1.2,Lam)
    print("N",N,"q_opt(0.8,1.2) =",o['Q']," nf=",o['nf'])
    for n in [2001,6001,12001]:
        qmax,qunc,qform=grid_max(N,M,alpha,0.125,0.8,1.2,n=n)
        print(f"  grid n={n}: constrained={qmax:.5f} unconstrained={qunc:.5f}")
    # also wide
    print(" q_opt wide =", q_opt(N,M,alpha,0.125,0.1005,1.8995,Lam)['Q'])
