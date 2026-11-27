import sys, math, json
sys.path.insert(0,'s/d')
from sum_version import run, sieve_lambda, singular_series
rows=[]
for N in [22054, 30030, 60060]:
    lam = sieve_lambda(3*N)
    a2 = N/10.0 - 1
    for frac in [0.1,0.2,0.35,0.5,0.7]:
        a1 = a2*(1-frac)
        if a1 < 3: continue
        o = run(N, a1, a2, lam=lam, verbose=False); rows.append(o)
json.dump(rows, open('s/d/sum_scan.json','w'), indent=1)
print(f"{'N':>7} {'a1':>8} {'a2':>8} {'C_N':>10} {'2S*intb':>10} {'C/mean':>7} {'||v_f||':>8} {'||v_g||':>8} {'model':>8} {'RHS':>9} {'R':>8} {'modelR':>8} {'J1/exp':>7}")
for r in rows:
    print(f"{r['N']:7d} {r['a1']:8.1f} {r['a2']:8.1f} {r['C_N']:10.2f} {2*r['S']*r['intb']:10.2f} "
          f"{r['C_N']/(2*r['S']*r['intb']):7.3f} {r['nvf']:8.4f} {r['nvg']:8.3f} {r['model']:8.4f} "
          f"{r['RHS']:9.4f} {r['R']:8.5f} {r['main_ratio']:8.5f} {r['J1']/r['J1_expect']:7.3f}")
best=max(rows,key=lambda r:r['R']); worst=max(rows,key=lambda r:r['main_ratio'])
print()
print("max R =", best['R'], "at N=",best['N'],"a1=",best['a1'])
print("max model ratio =", worst['main_ratio'], "at N=",worst['N'],"a1=",worst['a1'])
print("threshold 0.3 : ratio R/0.3 =", best['R']/0.3)
