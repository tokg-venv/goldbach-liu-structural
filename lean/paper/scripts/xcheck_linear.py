import math
def mobius(n):
    if n==1: return 1
    m=n; p=2; cnt=0
    while p*p<=m:
        if m%p==0:
            m//=p; cnt+=1
            if m%p==0: return 0
        p+=1
    if m>1: cnt+=1
    return (-1)**cnt
def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def lean_formula(N,X):
    return sum(mobius(k)*((X//k) - ((N-X-1)//k)) for k in divisors(N) if N-X-1>=0 or True)
def brute(N,X):
    cnt=0
    for m in range(1,X+1):
        if math.gcd(m,N)!=1: continue
        for n in range(1,X+1):
            if n==m: continue
            if (n-m)%N==0 or (m+n)%N==0:
                cnt+=1
    return cnt
ok=0; bad=0
for N in (12, 30, 100, 210, 1009):
    for X in range(N//2+1, N):
        if not (N < 2*X): continue
        a=lean_formula(N,X); b=brute(N,X)
        if a==b: ok+=1
        else:
            bad+=1
            if bad<5: print(f'MISMATCH N={N} X={X} lean={a} brute={b}')
print(f'matches: {ok}, mismatches: {bad}')