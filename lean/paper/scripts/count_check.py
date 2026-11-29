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
        k=1
        while m+k*N<=X:
            tot+=1; k+=1
        k=-1
        while m+k*N>=1:
            tot+=1; k-=1
        k=(m//N)+1
        while k*N-m<=X:
            if k*N-m>=1: tot+=1
            k+=1
    return tot
N=2003; ph=phi(N)
for X in (20000, 60000, 180000, 540000):
    c=count(N,X)
    es=2*X/N
    print(f'N={N} phi={ph} X={X} s={math.log(es):.3f} C={c} ratio={c/(ph*es**2):.6f}')
print('paper constant 3/8 =', 3/8, ' conjecture 1/2 =', 1/2)
print('expected C at 1/2 :', [ (ph*(2*X/N)**2/2) for X in (20000,60000,180000,540000)])