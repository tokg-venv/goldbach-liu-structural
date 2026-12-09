# Multi-band scan for the fixed bump-2 window

Fixed output window: the second bump on [0.001,0.01].  The input bands are
[K,2K) for K=1,2,4,8,16,32,64.  With

    F_k = (cumulative arithmetic mass - cumulative model mass) / S(N),

the scanned quantity is

    M_N = sum_{K in bands} (1/K) sum_{K <= k < 2K} |F_k/k|^2.

Data: [multiband_bump2_scan.csv](data/multiband_bump2_scan.csv).

## Results

| j | N | M_N | M_N/M_0 |
|---:|---:|---:|---:|
| 0 | 30030 | 6.6895e-6 | 1.000 |
| 1 | 60060 | 3.1936e-6 | 0.477 |
| 2 | 120120 | 4.4184e-6 | 0.661 |
| 3 | 240240 | 1.6615e-6 | 0.248 |
| 4 | 480480 | 3.7923e-7 | 0.0567 |
| 5 | 960960 | 8.1549e-8 | 0.0122 |
| 6 | 1921920 | 3.5033e-7 | 0.0524 |
| 7 | 3843840 | 9.2352e-8 | 0.0138 |
| 8 | 7687680 | 2.9170e-8 | 0.00436 |

So over j=0..8 the sampled multi-band sum falls by about a factor of 229,
but it is not monotone: there are rebounds at j=2, j=6 and j=7.

## Which bands drive the rebounds

Band share of M_N:

| j | K=1 | K=2 | K=4 | K=8 | K=16 | K=32 | K=64 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.00 | 0.04 | 0.00 | 0.22 | 0.52 | 0.21 | 0.02 |
| 2 | 0.04 | 0.09 | 0.20 | 0.21 | 0.27 | 0.16 | 0.03 |
| 5 | 0.04 | 0.16 | 0.08 | 0.13 | 0.17 | 0.12 | 0.29 |
| 6 | 0.54 | 0.12 | 0.22 | 0.07 | 0.03 | 0.01 | 0.01 |
| 8 | 0.36 | 0.21 | 0.07 | 0.02 | 0.08 | 0.10 | 0.15 |

The j=6 rebound is driven by the K=1 band (54% of the total); at j=8 the
K=1 and K=2 bands together carry 57%.  In contrast, at j=0 the K=16 band
carries 52%.  High-shift bands decay faster in this range, while low-shift
bands take over later.

## Reading

- On this finite doubling sample there is **no uniform positive lower bound**
  and also **no monotone decay**.
- The overall downward trend is strong (about 229x), consistent with the
  moving-band certificate's qualitative behavior.
- The rebounds are not a single anomalous point: they are explained by
  low-k bands (K=1,2) becoming dominant at late j.
- This is a numerical diagnostic of the handoff quantity, not the exact
  handoff inequality and not a proof about (S).

## Next

The natural next questions are:

1. Extend j beyond 8 with a segmented sieve and/or interval arithmetic.
2. Test whether the low-k bands' late-time dominance persists or is a
   finite-sample artifact.
3. For a disproof attempt, look for a mechanism that keeps K=1,2 positive
   along an infinite subsequence; for a proof attempt, prove uniform decay of
   the full band sum, including the low-k components.
