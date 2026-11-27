
import math
g = dict(g1=14.87710,g2=9.11587,g3=0.84289,g4=23.60636,g5=19.51976,
         g6=1.63357,g7=3.79029,g8=0.60962,g9=5.27231,g10=5.40996,
         g11=0.10191,g12=0.66821)
F = 3*g['g1']+g['g2']-4*g['g3']-g['g4']-g['g5']+g['g6']+g['g7'] \
    -2*g['g8']-g['g9']-g['g10']-g['g11']-g['g12']
C = F + 4*g['g3']
print(F, C)
g3 = lambda tau: 8*math.log((1-tau)/tau)
for a in (1.9,1.85,1.8,1.75,1.7,1.65,1.6,1.55,1.5):
    t=(a-1)/a; need=4*g3(t)
    print(f"{a:.2f} tau={t:.5f} need_C={need:.4f} deficit={need-C:+.3f} (EH: {2*g3(t)-C:+.3f})")
I=lambda u: math.log(u)-math.log(1-2*u)
print(8*(I(1/3)-I(4/53)), 8*(I(3/11)-I(4/53)))
