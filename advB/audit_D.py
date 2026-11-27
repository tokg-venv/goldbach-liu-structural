"""advB/audit_D.py -- final independent reconstruction of Q and comparison with rig2."""
import json, mpmath as mp
mp.mp.dps = 50
B = json.load(open('advB/B_result.json'))
A = mp.mpf(B['A'])   # exact-rational Lambda sum
sumRJ = mp.mpf('0.002603099893576263')   # audit C, GL8; |err| < 1e-13 conservatively
err_sumRJ = mp.mpf('1e-13')
# S(N) interval from audit A (C_2: Pmax=1e7 Euler product + explicit tail)
S_lo = mp.mpf('1.3205121519916821469'); S_hi = mp.mpf('1.3205122840429184665')
# Theta_K = -S(N)*sumRJ  in [-S_hi*(sumRJ+err), -S_lo*(sumRJ-err)]
TK_lo = -S_hi*(sumRJ+err_sumRJ); TK_hi = -S_lo*(sumRJ-err_sumRJ)
RHS_lo = A + TK_lo; RHS_hi = A + TK_hi
print('A (exact)      =', mp.nstr(A,32))
print('Theta_K        in [', mp.nstr(TK_lo,20), ',', mp.nstr(TK_hi,20), ']')
print('RHS = A+ThetaK in [', mp.nstr(RHS_lo,20), ',', mp.nstr(RHS_hi,20), ']   width', mp.nstr(RHS_hi-RHS_lo,4))
print('rig2 RHS      in [ 0.2921517023876624 , 0.2921517119771491 ]  -> mine contained?',
      RHS_lo>mp.mpf('0.2921517023876624') and RHS_hi<mp.mpf('0.2921517119771491'))
# norms from audit A (+ conservative slack)
nf2 = mp.mpf('1.0000000000002134573'); ng2 = mp.mpf('1.000011005057519')
nf2_s = mp.mpf('2e-12'); ng2_s = mp.mpf('1e-13')
nf2_lo, nf2_hi = nf2-nf2_s, nf2+nf2_s
ng2_lo, ng2_hi = ng2-ng2_s, ng2+ng2_s
Q_lo = RHS_lo/(mp.sqrt(nf2_hi)*mp.sqrt(ng2_hi))
Q_hi = RHS_hi/(mp.sqrt(nf2_lo)*mp.sqrt(ng2_lo))
print('||v_f||^2 =',mp.nstr(nf2,22),' ||v_g||^2 =',mp.nstr(ng2,22))
print('Q in [',mp.nstr(Q_lo,22),',',mp.nstr(Q_hi,22),']  width',mp.nstr(Q_hi-Q_lo,3))
rQ = [mp.mpf('0.2921500823719203'),mp.mpf('0.29215010795608415')]
print('rig2 Q       [',rQ[0],',',rQ[1],']   mine inside?',Q_lo>rQ[0] and Q_hi<rQ[1])
# delta_N: independent interval from audit A
d_lo = mp.mpf('0.28646628021704980649'); d_hi = mp.mpf('0.28646629454036575014')
rd = [mp.mpf('0.28646616017548776'), mp.mpf('0.2864663034087469')]
print('delta_N in [',mp.nstr(d_lo,20),',',mp.nstr(d_hi,20),']  rig2',[mp.nstr(x,16) for x in rd],
      ' mine inside?', d_lo>rd[0] and d_hi<rd[1])
print('margin Q_lo - delta_hi =', mp.nstr(Q_lo-d_hi,12), ' relative =', mp.nstr((Q_lo-d_hi)/d_hi*100,8),'%')
print('margin / (Q width) =', mp.nstr((Q_lo-d_hi)/(Q_hi-Q_lo),8))
print('delta_N(30030) check from audit A: 0.43231024085422910078 vs reference 0.4323102395875476 (diff %.2e)'%float(mp.mpf('0.43231024085422910078')-mp.mpf('0.4323102395875476')))
# hypothetical factor checks
print('if identity had extra factor N: Q ~', mp.nstr(Q_hi*14002,10), '>> |T_N| baseline 0.338 (would violate C-S)')
print('if identity had extra 1/N  : Q ~', mp.nstr(Q_lo/14002,10), '<< delta_N (certification void)')
print('Q / |T_N| (baseline 0.338172) =', mp.nstr(Q_lo/mp.mpf('0.338172'),8))
json.dump(dict(A=str(A),ThetaK=[mp.nstr(TK_lo,25),mp.nstr(TK_hi,25)],
   RHS=[mp.nstr(RHS_lo,25),mp.nstr(RHS_hi,25)],Q=[mp.nstr(Q_lo,25),mp.nstr(Q_hi,25)],
   delta=[mp.nstr(d_lo,25),mp.nstr(d_hi,25)],margin=mp.nstr(Q_lo-d_hi,15),
   margin_rel=mp.nstr((Q_lo-d_hi)/d_hi,10),nf2=mp.nstr(nf2,20),ng2=mp.nstr(ng2,20)),
   open('advB/D_result.json','w'),indent=1)
