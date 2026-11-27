import json, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
print('P top-eigvec freq fractions (per-line FFT energy): below/core/above')
for N in (2986, 4006, 10006):
    d = json.load(open(os.path.join(D, f'band2_N{N}_T10_dt0.1.json')))
    print(N, [(round(v['eig'], 2), round(v['below'], 3), round(v['core'], 3), round(v['above'], 3)) for v in d['vec_energy_P'][:3]])
    print('  T top vec:', [(round(v['eig'], 3), round(v['below'], 3), round(v['core'], 3), round(v['above'], 3)) for v in d['vec_energy_T'][:3]])
d = json.load(open(os.path.join(D, 'band2_N2986_T20_dt0.1.json')))
print('T=20 full norms:', {k: round(v, 4) for k, v in d['full_norms'].items()})
for bn in ('low[0,X0)', 'core[X0,X0+2]', 'high[X0,inf)'):
    print('T=20', bn, {k: round(v, 4) for k, v in d['bands'][bn]['adm'].items()})
for nm in ('T', 'P', '-(D+K)', '-D', '-K'):
    print('T=20 blocks', nm, {k: round(v, 4) for k, v in d['blocks'][nm].items()})
