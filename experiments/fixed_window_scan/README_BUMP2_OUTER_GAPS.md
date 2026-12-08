# Certified outer gaps for the second bump

Fix the output bump on $[0.001,0.01]$ and take $N=30030\cdot2^j$, $0\le j\le15$. Use the [exact cumulative-load formula](../../docs/S-OUTER-GAPS.md) for inputs supported on the gaps between shifts. The input is an arbitrary Hardy density with the stated support. In particular, its physical derivative may have nonzero integral, so the primitive is measured from zero without centering. The score $q_{\rm gap}$ is the exact optimum on the selected gaps for this output, and is a lower bound for the original normalized negative-frequency norm.

The four input bands are $[0.5,8.2]$, $[8.2,16.2]$, $[16.2,32.2]$, and $[32.2,64.2]$. Within each band integrate over its intersection with $[k+0.01,k+0.99]$. The omitted initial gap from $0.5$ to $0.99$ has zero prefix. Beyond $8.2$ let $F_8$ be the prefix after eight shifts, and split each gap value as $F_k=F_8+(F_k-F_8)$. The CSV encloses both component scores and the signed cross term in the squared score. Disjoint bands combine by adding their squared scores.

## Results

The table gives outward-rounded enclosures. All score columns use units of $10^{-4}$. The outer column combines all three outer bands.

| $j$ | Gaps through $8.2$ | Outer gaps through $64.2$ | Outer score from $F_8$ alone | Outer score from $F_k-F_8$ alone |
|---:|---:|---:|---:|---:|
| 10 | [1.079, 1.090] | [3.263, 3.292] | [0.745, 0.753] | [3.156, 3.182] |
| 11 | [2.138, 2.155] | [2.522, 2.546] | [0.480, 0.487] | [2.180, 2.199] |
| 12 | [2.840, 2.860] | [3.412, 3.440] | [2.604, 2.622] | [1.142, 1.155] |
| 13 | [1.507, 1.520] | [1.900, 1.922] | [0.475, 0.482] | [2.157, 2.179] |
| 14 | [0.655, 0.664] | [0.483, 0.496] | [0.115, 0.121] | [0.540, 0.550] |
| 15 | [0.323, 0.330] | [1.401, 1.419] | [0.648, 0.656] | [0.883, 0.896] |

At $j=10$ the outer score is driven by the shifts after eight. At $j=12$ the carried prefix is larger than the new component, and their cross term is positive. At $j=13$ that cross term is negative. At $j=15$ the outer score rebounds even as the inner score drops. The new component and the carried prefix contribute a positive cross term of about $7.7\times10^{-9}$ to the squared score at this point. The outer score at $j=15$ is still below the outer scores at $j=10$, $11$, $12$, and $13$. A uniform positive lower bound along an infinite subsequence remains open.

## Continuous certification

- The segmented integer sieve keeps the base of each prime power, including squares and higher powers. The arithmetic masses use Arb logarithms, roots, and the enclosed singular series. The model for shift $k$ uses the exact ratio $\mathfrak S(kN)/\mathfrak S(N)$, including extra prime factors of $k$ beyond 13.
- Only whole shift masses enter on the gaps. For the model mass integrate $b(t)h_k(t)$, where $b(t)=\exp(4-1/[t(1-t)])$, $x=0.001+0.009t$, and $h_k(t)=\sqrt{k+x}-\sqrt{k-x}$. With $y=1/[t(1-t)]\ge4$, differentiation and $\sup_{y\ge4} y^a e^{4-y}=4^a$ for $a\le4$ give $|b'|\le16$ and $|b''|\le416$. For $k\ge1$, the three bounds $|h_k|\le0.011$, $|h_k'|\le0.01$, and $|h_k''|\le0.0001$ give $|(b h_k)''|<6$. The scaled composite midpoint error per shift before multiplying by the singular-series ratio is at most $0.009\cdot6/(24\cdot512^2)$.
- Each reciprocal-weight integral uses its analytic antiderivative. The output norm uses the existing interval panel enclosure. The direct full prefix and the incoming/fresh decomposition enclose the same squared score; the script takes their intersection. For $j=0$–$12$, the scores computed with centering restored on the seven interior gaps overlap all 13 [archived enclosures](data/bump2_gap_derivative_scores.csv).

[Certified band scores and cross terms](data/bump2_outer_gaps.csv)

Run with NumPy and python-flint installed.

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_outer_gaps.py
```
