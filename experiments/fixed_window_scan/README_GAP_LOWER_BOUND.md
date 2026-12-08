# Provisional gap-only lower bound for q_cont

Status: calibration not yet matched to the supplied 62.1/83.1/54.2/72.9
percentages.  This file records the exact conventions used by the current
prototype so the discrepancy is reproducible.

## Current conventions

- source functionals act on psi (the P1 variable of build_Mg);
- F_ar and F_md are cumulative total masses C_k @ 1;
- gaps are [k+0.1, k+0.9] for k=1..7, plus [8.1,8.2];
- weight is du/W_fun(u);
- q_cont^2 = 2 pi/(||v_f||^2 S(N)^2) * min_{a,b} int |F_ar-a-bF_md|^2 du/W.

Data: [gap_lower_bound.csv](data/gap_lower_bound.csv).

## Current numbers

| N | q_cont | q_fe | q_cont/q_fe |
|---:|---:|---:|---:|
| 30030 | 5.19354e-3 | 9.00146e-3 | 0.5770 |
| 60060 | 3.67008e-3 | 5.71173e-3 | 0.6426 |
| 40022 | 6.57698e-3 | 3.26179e-2 | 0.2016 |
| 100002 | 3.32350e-3 | 5.41231e-3 | 0.6141 |

The supplied values are 0.621, 0.831, 0.542, 0.729.  The discrepancy is
largest for 40022, where the gap-cumulative cancellation is strong.

## Calibration variants tried

- mass vector on g=1 (1/sqrt(u)): ratios 0.378 for 30030;
- mass vector on psi=1 (ones): 0.577;
- mass vector sqrt(u): 0.969;
- including the full interval with cumulative jumps at group centres: 0.701
  for 30030; support-only intervals: 0.381;
- W inverted: ratios of order 10^2, clearly the wrong normalization.

No single tested variant reproduces all four supplied percentages.  The next
step is to build F_ar,F_md from the actual source density and endpoint terms,
not from the total group mass only, and to check the 40022 case first.

This is provisional numerical evidence, not a proof.
