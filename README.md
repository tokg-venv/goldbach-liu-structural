# Structural results for the Li–Liu residual operator

Companion repository to the note *Band-limited collapse and structural bounds for the
residual operator in a conditional proof of Goldbach*.

Li and Liu proved that the generalized Riemann hypothesis for Dirichlet $L$-functions,
together with either of two spectral hypotheses $(S)$ and $(R)$ on a residual
Hilbert–Schmidt operator $T_N$, implies the binary Goldbach conjecture. This repository
records what can be said about $T_N$ independently of whether $(S)$ or $(R)$ is true.

## Headline results

| Result | Status |
|---|---|
| $(R)$ is false inside the paper's own range $N>e^{10}$ | **Certified** at $N=90014$ (margin 32.54%), $90026$ (13.92%), $40022$ (0.329%), by exact rational and interval arithmetic |
| Band-limited collapse: $\langle P_Nh,h\rangle=\langle D_Nh,h\rangle$ and $\langle K_Nh,h\rangle=0$ below the threshold | Proved |
| General matrix-element identity, with no restriction $b_f+b_g\le2$ | Proved |
| Exact strength of $(S)$: $(S)(h)\iff \bar c\le\Theta(\eta_N)\iff h\le h_{\mathrm{crit}}(N)$ | Proved |
| $\min_N h_{\mathrm{crit}}(N)=1.4604$ over $N\in[22028,30000]$ | Certified numerically (full $2p$ and $2^a p$ families) |
| No level-of-distribution hypothesis implies $(S)$ | Proved; what is needed is a two-point $\Lambda\Lambda$ estimate |
| Heavy tail of $\bar c$ | **Undetermined**: no established $\xi>0$, but $\xi>0.38$ not excluded |
| Counting in the linear regime ($e^s$ term of Prop. 3.5) | Proved, and formalised in Lean |
| The $e^{2s}$ constant of Prop. 3.5 | **Corrected: $3/8$ was wrong, it is $1/2$** — hand count, proof, numerics, and formalised in Lean **both as an exact finite sum and as an asymptotic with explicit error terms** |
| Lean formalisation | At `bbc0d1f`, full build passed with 10,695 jobs. Audit covered 1,748 declarations, with zero unexpected axioms. |
| `grh-compact` build | Compiles: 9843 jobs, zero errors, 796 oleans, 112854 lines |
| GRH is imported, not assumed | `lean/paper/src/GRHAvailable.lean` re-exports the five theorems of `lean/grh-lean/grh-compact` (`riemannHypothesis` and the four Dirichlet statements); their `#print axioms` is exactly `[propext, Classical.choice, Quot.sound]` |

## Layout

| Path | Contents |
|---|---|
| `docs/paper/` | LaTeX source of the note (`main.tex`); build with `tectonic -X compile main.tex` |
| `docs/README.md` | Master index: every document, the theorem table, and the verification matrix |
| `docs/T轮-结构结果.md` | The exact strength of $(S)$, the vacuity of the AP reduction, and the tail risk |
| `docs/failures-失败路线全集.md` | 19 closed routes, each with the numbers that closed it |
| `docs/process-研究过程实录.md` | 13 implementation errors caught, 4 verdict flips, and the methodology |
| `docs/S轮深挖-结构结果.md`, `docs/structural-results-compendium.md` | Structural determination of $(S)$ and $(R)$ |
| `rig1/`, `rig2/`, `rig3/` | Matrix-element identity, certified interval arithmetic, $W^{1,2}_c$ extension |
| [`lean/paper/`](lean/paper/README.md) | Lean project, pinned dependencies, and verified proof status |
| `lean/grh-lean/grh-compact/` | The GRH formalisation, compiled from source; `lean/grh-build.log` and `lean/audit-report.txt` are the evidence |
| `SUMMARY.md` in `docs/` | One-page summary of what is and is not done |
| `n0/`, `c3prime/` | Certification of the $(R)$ counterexamples |
| `u1/`, `w1/`, `w2/`, `w3/` | Family scans: $(S)$ failure density and the tail index of $\bar c$ |
| `t1/`, `t2/`, `t3/`, `v1/` | Exact strength of $(S)$; vacuity of AP reductions; extreme-value analysis; Hilbert–Schmidt route |

Each directory contains a `report.md` with the result, the grading of every claim, and the
exact commands that reproduce the numbers.

## Formalization (Lean)

The full Lean build covers the closed band collapse at `exp Ξ ≤ N/2`,
including equality, the Hardy operator and matrix-element formulas, and
the original Hexagon density conclusion. Lean verifies both the three
fixed counterexamples to (R) and the existence of arbitrarily large even
counterexamples. Li–Liu's main theorem uses the fixed GRH dependency and
still requires a width satisfying (S).
[Proof status](lean/paper/README.md#verified-proof-status)

For a new machine, initialize the Goldbach support submodule and set up the
pinned external GRH and Mathlib checkouts before building. The handoff guide
lists every external package and the Lake targets for the imported
`ConditionalGoldbach.Proofs.*` modules.
[Build and dependencies](lean/paper/README.md#pinned-dependencies)

## Conventions

All computations use the imprimitive-character convention of the paper under discussion:
the sum runs over *all* odd characters modulo $N$, including those vanishing on non-units,
so that the Euler factor $\varepsilon_\chi$ must be retained. Replacing $g_\chi$ by
$L'/L(u,\chi^*)$ alone is a common error and changes the numbers.

Acceptance value: $\delta_N(30030)=0.4323102395875476$.

## Open spectral condition

The existence of a width satisfying $(S)$ remains open.
[Remaining work](docs/REMAINING.md)

## License

CC BY 4.0 — see `LICENSE`.
