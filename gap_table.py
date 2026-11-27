import math
C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423
for e in [6, 10, 12, 20, 30, 50, 100]:
    N = 10.0**e
    L = math.log(N); S = 2*C2
    h = math.log(L)
    eta = h*h*L**3/(N*S)
    delta = math.sqrt(S/N)*L**1.5
    needS = S/(2*h*math.sqrt(1-eta))
    print(f"N=1e{e:<3} logN={L:8.1f} (logN)^2={L*L:12.0f} S={S:.3f} h={h:4.2f} needS={needS:.3e} delta={delta:.3e} gap={L*L/needS:.1e}")
