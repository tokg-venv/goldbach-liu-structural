r/n -- task-32: R_N = ||T_N||/delta_N at the PAPER normalisation alpha = alpha_N = 1/log N
===========================================================================================

Main result (see report.md):
  Along alpha = alpha_N = 1/log N, beta = 1/8 (paper (2.14)), ||T_N|| is a CONSTANT plateau
  1.269 +- 0.010 for N = 2986 ... 30030 (7 points, 10x range in N, 1.7% spread), while
  delta_N = sqrt(S(N)/N)(log N)^{3/2} keeps decaying.  Hence
      N      2986    4006    6006   10006   14002   22054   30030
      ||T||  1.2742  1.2691  1.2532 1.2659  1.2741  1.2739  1.2753
      delta  .47612  .43387  .64900 .32115  .28647  .24474  .43231
      R_N    2.676   2.925   1.931  3.942   4.448   5.205   2.950
  For the N=2p family (S ~ 1.3205) the log-log fit is  R_N = 0.1853 * N^{0.3329} ,
  i.e. R_N ~ N^{1/3} ~ 1/delta_N -> infinity.  The points N=22054=2*11027 and
  N=30030=2*3*5*7*11*13 lie in the paper's own stated domain (N > e^10, alpha_N < 1/10;
  strip widths 0.0259 / 0.0280 = same as r-h's baseline 0.025) and still show the plateau.
  N=30030 is the paper's own Appendix-B example; our delta_N = 0.4323102395875476 matches
  the paper's printed delta_N = 0.432310239587548 (liu-goldbach.txt L3152) to 15 digits.

  => (S) FALSE (its threshold S/(2h) -> 0 while ||T_N|| = O(1) ~ 1.27)
  => (R) FALSE (||T_N|| > delta_N, margin growing)

  r-h's fixed-alpha observation R_N ~ 2.05-2.3 (nearly constant) is REPRODUCED here at
  alpha=0.10 fixed (N=194..2402: 2.05, 2.09, 2.30, 2.12) but it is a fixed-alpha coincidence:
  at fixed alpha ||T_N|| ~ N^{-0.245} and delta_N ~ N^{-0.237} almost cancel.  Along the
  paper's alpha_N path, ||T_N|| stops decaying (plateau) and R_N diverges.

Files:
  ncore.py        general-N operator: P_N + D_N + K_N, Hermitian, eigvalsh; direct mod-N
                  Hurwitz representation of g_chi (the paper's imprimitive object),
                  plus Euler-route g_prim + e_chi (used as an independent cross-check).
  ncore_fft.py    g_chi for N=2p via the group FFT (affordable for p ~ 10^4).
  verify.py       (1) Hurwitz zeta/zeta' vs mpmath; (2) 3 routes for g_chi at N=194 (2.4e-13);
                  (3) the (3.7)/(3.8) Euler-factor identity at N=210=2*3*5*7 for ALL 24 odd
                      characters (1.4e-11)  -- includes the p=2 factor, which is easy to forget.
  verify_fft.py   FFT route vs direct route at N=2986 (4.7e-12).
  conv.py         dt / T convergence at N=194, alpha=0.10.
  conv2.py        beta(width) dependence and fixed-alpha N-dependence.
  run_main.py     main runs; modes: main | T20 | eulercheck | fft | fixed.
  summary.py      summary tables + data_main.json.

Repro:
  ./.venv/bin/python r/n/verify.py ; ./.venv/bin/python r/n/verify_fft.py
  ./.venv/bin/python r/n/conv.py conv ; ./.venv/bin/python r/n/conv2.py ndep
  ./.venv/bin/python r/n/run_main.py main 2986,4006,6006,10006
  ./.venv/bin/python r/n/run_main.py fft 14002,22054
  ./.venv/bin/python r/n/summary.py

Caveats (read report.md section 4.2):
  * T=10 under-estimates ||T_N|| by ~2-7% (T=20 at N=2986 gives 1.3071; T=40 at N=194 gives
    +6.8% over T=10) -> true R_N is ~5% larger.  Direction strengthens the conclusion.
  * at N=2986/4006 the strip is very narrow (beta-alpha_N = 2.6e-5 / 4.5e-3); narrow strips
    inflate the norm by ~10-19% (measured beta-table).  N=10006/14002 have beta-alpha =
    0.0164/0.0203, close to the 0.025 used by r-h; N=6006 (0.0101) has the SMALLEST norm,
    so the plateau is not a width artefact.
  * not a proof: finite N, finite T, discretised operator.
