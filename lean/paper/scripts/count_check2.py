import math
def phi(n):
    r=n; x=n; p=2
    while p*p<=x:
        if x%p==0:
            while x%p==0: x//=p
            r-=r//p
        p+=1
    if x>1: r-=r//x
    return r
def count(N,X):
    tot=0
    for m in range(1,X+1):
        if math.gcd(m,N)!=1: continue
        tot += (X-m)//N + (m-1)//N + (X+m)//N - m//N
    return tot
for N in (2003, 2*3*5*7*11, 90001):
    ph=phi(N)
    for X in (200000, 800000):
        c=count(N,X)
        es=2*X/N
        pred=ph*es**2/2
        print(f'N={N:6d} phi={ph:6d} X={X:7d} s={math.log(es):.3f} ratio={c/(ph*es**2):.6f} rel_err_vs_1/2={(c-pred)/pred:+.5f}')