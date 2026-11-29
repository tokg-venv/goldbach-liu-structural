import math
def formula(N,X):
    tot=0
    for m in range(1,X+1):
        if math.gcd(m,N)!=1: continue
        tot += (X-m)//N + (m-1)//N + ((X+m)//N - m//N)
    return tot
def brute(N,X):
    tot=0
    for m in range(1,X+1):
        if math.gcd(m,N)!=1: continue
        for n in range(1,X+1):
            if n==m: continue
            if (n-m)%N==0 or (m+n)%N==0:
                tot+=1
    return tot
ok=0; bad=0
for N in (3,4,5,7,10,12,15,20):
    for X in range(1, 40):
        if N<=2: continue
        a=formula(N,X); b=brute(N,X)
        if a==b: ok+=1
        else:
            bad+=1
            if bad<6: print(f'MISMATCH N={N} X={X} formula={a} brute={b}')
print(f'matches: {ok}, mismatches: {bad}')