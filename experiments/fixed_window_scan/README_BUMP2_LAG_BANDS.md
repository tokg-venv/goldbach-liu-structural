# Certified lag bands for the second bump

Fix the second bump and $K=\lfloor N^{1/5}\rfloor$ along $N=30030\cdot2^j$. A pair $h<l$ has two large indices when $h\ge L=\max(9,\lceil K/2\rceil)$. Also record the complementary pairs $9\le h<L$ and the sum over all post-eight pairs. Use lag $\ell=l-h$ and the fixed half-open boundaries $0,1/8,1/4,1/2,1,3/2,2$ for $\ell/K$. Equality at an internal boundary belongs to the band on its right. The script uses integer comparisons throughout.

The contribution is $2w_l a_h a_l$ with $a_h=\sqrt h\,D_{N,h}$. The CSV also encloses the corresponding residual contribution using $F_h-F_{h-1}$ in place of $a_h$. Each product and sum is computed with Arb from the [certified shift increments](data/bump2_shift_cross_increments.csv). Adding the two complementary scopes and summing over lag bands is checked against the earlier cross and diagonal certificates. An independent exact rational calculation checked all lag-band pair counts and enclosures.

## Two large indices

The arithmetic cross intervals below are in units of $10^{-12}$, rounded outwards. The $[3/2,2)$ band has no pairs when both indices are large.

| $j$ | $[0,1/8)$ | $[1/8,1/4)$ | $[1/4,1/2)$ | $[1/2,1)$ | $[1,3/2)$ | Sum |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | [176.12,176.41] | [-119.90,-119.59] | [174.09,174.53] | [139.47,139.79] | [3.36,3.41] | [373.16,374.52] |
| 16 | [7.33,7.51] | [-37.36,-37.17] | [20.63,20.89] | [-15.50,-15.28] | [-7.13,-7.09] | [-32.00,-31.16] |
| 17 | [-6.88,-6.73] | [1.58,1.71] | [-7.00,-6.82] | [-3.30,-3.13] | [0.44,0.47] | [-15.13,-14.52] |
| 18 | [-0.70,-0.57] | [-7.42,-7.30] | [-0.33,-0.16] | [-2.82,-2.67] | [0.14,0.17] | [-11.09,-10.54] |
| 19 | [-7.17,-7.05] | [-0.26,-0.15] | [1.29,1.45] | [-1.51,-1.38] | [-0.51,-0.49] | [-8.15,-7.64] |

- From $j=12$ to $j=13$, the two-large cross term gains $[680.76,683.54]\times10^{-12}$. Its biggest gain is in $[1/2,1)$, followed by $[0,1/8)$ and $[1/8,1/4)$. Pairs touching a smaller index provide a comparable gain of $[710.53,711.79]\times10^{-12}$.
- From $j=15$ to $j=16$, the two-large cross term **loses** $[34.62,36.40]\times10^{-12}$, chiefly in $[1/8,1/4)$. The rebound in the overall cross term comes from pairs touching a smaller index. These gain $[94.72,95.58]\times10^{-12}$, of which $[56.22,56.41]\times10^{-12}$ comes from $[1/4,1/2)$. The comparison uses the relative cutoff $L$ at each modulus.
- The negative contribution at $j=17$ is spread chiefly over $[0,1/8)$ and $[1/4,1/2)$. At $j=18$, $[1/8,1/4)$ dominates, and at $j=19$, $[0,1/8)$ dominates. The residual increments give the same attribution. The late diagonal decreases across these sampled exponents, from about $2.88\times10^{-10}$ at $j=13$ to $9.91\times10^{-12}$ at $j=19$.

[All certified bands and diagonals](data/bump2_lag_bands.csv)

With NumPy and python-flint installed, reproduce the table directly from the existing increment certificates.

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_lag_bands.py
```

The [analytic bounds](../../docs/S-MOVING-BAND-LAGS.md) remove the model correction and sufficiently small indices from each fixed lag band under GRH. The main bands and the late diagonal still lack a decay proof on the doubling family.
