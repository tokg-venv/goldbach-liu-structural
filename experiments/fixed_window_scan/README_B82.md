# B=8.2 frozen-f scan and per-shift contributions

Baseline: commit a26775b.

Fixed f: the five frozen bump coefficients (support [1e-4, 0.1]).
g support: (1/2, 8.2), P1 finite elements, single model constraint
sum_k S(kN) J_k(f,g)=0.  Kmax=8.  The free value uses Car+Cmd; the K-elim
value projects Car onto the orthogonal complement of Cmd.

## Moduli

- independent, increasing: 20010, 30030, 40022, 50050, 60060, 75000, 100002.
  40022 is the old held-out modulus, not used to fit f.
- reference checks only: 90014, 90026 (the fitting pair).

Data: [b82_scan.csv](data/b82_scan.csv).

## Result

| N | Q_N/S | largest shifts |
|---:|---:|---|
| 20010 | 2.5320e-2 | c1 1.198e-2, c3 5.216e-3, c4 4.603e-3 |
| 30030 | 9.0015e-3 | c4 4.195e-3, c3 2.682e-3, c1 2.280e-3 |
| 40022 | 3.2618e-2 | c2 1.125e-2, c3 9.676e-3, c6 6.447e-3 |
| 50050 | 6.7202e-3 | c6 4.168e-3, c5 1.442e-3, c7 1.248e-3 |
| 60060 | 5.7117e-3 | c2 4.970e-3, c5 3.033e-4, c4 2.292e-4 |
| 75000 | 8.7503e-3 | c1 3.350e-3, c2 2.154e-3, c6 1.516e-3 |
| 100002 | 5.4123e-3 | c1 3.293e-3, c4 8.484e-4, c7 3.676e-4 |
| 90014 | 1.6306e-2 | c2 8.823e-3, c3 3.326e-3, c4 2.679e-3 |
| 90026 | 1.8616e-2 | c2 1.448e-2, c1 2.206e-3, c5 4.022e-3 |

For the reference moduli, only k=2 is consistently dominant (90014 and
90026).  For the independent set the dominant shift moves: k=1 at
20010/75000/100002, k=4 at 30030, k=2 at 40022/60060, k=6 at 50050.
The 40022 witness also has substantial k=3 and k=6.

## Comparison with the five-bump upper bound

The supplied B=4.2 joint five-bump free upper bounds were

| N | B=4.2 five-bump upper bound | B=8.2 frozen f K-elim |
|---:|---:|---:|
| 40022 | 0.02370 | 0.03262 |
| 90014 | 0.01470 | 0.01631 |
| 90026 | 0.01843 | 0.01862 |

All three reproduce the supplied values.  Enlarging only the input support
beats the B=4.2 joint five-bump upper bound on all three; 90026 has only a
1.0% margin, the other two are larger.

## Reading

- The B=8.2 new-moduli column is not monotone in N.  20010 and 40022 are high;
  30030, 50050, 60060, 100002 are low.  Q_N/S is controlled by the particular
  arithmetic blocks, not by size alone.
- There is no universal pair of shifts.  k=2 is important for both reference
  moduli and several independent ones, but k=1, k=4 and k=6 take over
  elsewhere.  This favors a target stated as a signed sum over shifts, not a
  single fixed k.
- The K-elim/free ratio at B=8.2 is at least 0.99904 over the nine moduli
  (minimum at 40022), i.e. all retain at least 99.90%; the single K constraint
  is essentially free once B is this wide.
- The next arithmetic object should therefore be the signed cumulative sum
  over k, with the dominant k list recorded per modulus.

This is a numerical scan, not a Lean proof.
