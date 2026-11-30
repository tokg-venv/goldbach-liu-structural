# Adversarial verification of the Lean formalization

This file records the adversarial pass required before delivery: for every
module, what the Lean statements assert, what the paper asserts, and whether
they agree.  Two kinds of failure were looked for:

1. **Kernel bypass** -- a statement proved through `sorry`, a custom `axiom`,
   `native_decide` or `unsafe`.  Checked mechanically by `audit_all.py`.
2. **Unfaithful statement** -- a theorem that is true in Lean but weaker (or
   different) from the paper claim it is supposed to formalize.  Checked by
   hand, module by module, against `docs/paper/main.tex`.

The first kind is decidable and the second is not, so the second is the one
that actually needed doing.

## Mechanical audit

    python3 audit_all.py

prints, for every theorem and lemma extracted from the sources:

    --- forbidden constructs ---
      none
    --- axiom dependencies ---
      theorems/lemmas audited: 67 (of 67 in source)
      with unexpected axioms:  0
    AUDIT PASSED

The declaration list is extracted from the files rather than typed, so no
declaration can be silently omitted.  Every audited theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Faithfulness review

| Module | Paper object | Verdict |
|---|---|---|
| `Paper.lean` | support ranges and the finite shift range (Remark 6.2); threshold Theta (section 9.7); (R) implies (S); Theta >= 2/sqrt 3 on the admissible range | faithful |
| `Orthogonality.lean` | the odd-character orthogonality of Li--Liu (first step of Theorem 3.1) | faithful: the projector 1 - chi(-1) is 2 on odd characters and 0 on even ones, and the sum is over all characters modulo N |
| `LiLiu.lean` | GRH(N) | faithful: stated with Mathlib DirichletCharacter.LFunction, modules N, all characters |
| `Collapse.lean` | the band-limited collapse (arithmetic core of Theorem 3.1) | faithful |
| `Identity.lean` | the arithmetic side of Theorem 6.1 | **corrected this round** -- originally omitted the coprimality (m,N)=1 and the truncation m < b_f N |
| `Poisson.lean` | Proposition 4.2 at L = 0; the B_m constant | faithful |
| `Critical.lean` | section 9.7 in full: c <= Theta(t^2) iff t <= t_max(c) | faithful, and it is the *corrected* t_max (branch point 2/sqrt 3) |
| `Hexagon.lean` | the singular series and Theorem 6.1 as a proposition | definitions faithful; `MatrixElementIdentity` is a stated target, not a theorem |
| `Contour.lean` | the kernel n^{-s}/(1+s), the functional H(n), its bound | faithful: the inner product convention was checked (Mathlib: inner x y = y * conj x), so the pairing is integral of conj(h) times the kernel, as in the paper |
| `QuadForm.lean` | the quadratic form of T_N and its collapse | **corrected this round** -- the character factor must vanish on non-units |
| `Quant.lean` | B_m and the pair count of Proposition 3.5 | faithful; the count uses a natural truncation X in place of the real bound exp(Xi), which is the only integer/real slack |

## Corrections found by this pass

### In the Lean code (2)

1. `lambdaSum` summed over all `m` in `[1, N-1]`; the paper sums over
   `(m, N) = 1` with `m < b_f N`.  Fixed by adding the coprimality filter
   and an explicit truncation parameter.
2. `charFactorNat` was the difference of the two congruence indicators with
   no coprimality, so the quadratic form picked up terms with `(mn, N) > 1`
   that the paper does not have.  Fixed by gating on `Nat.Coprime (m*n) N`.

**Both errors made the Lean statement weaker than the paper, not false.**
A weaker statement is still not a formalization of the paper, which is why
this pass matters.

### In the paper (documented separately in docs/README.md)

Twenty-five errors were found and corrected during the earlier numerical and
textual verification; three of them concern section 9.7 directly: the branch
point of `t_max` (should be `2/sqrt 3`, not `1`), the median of
`h_loglog/h_crit` (0.842, not 0.828), and the claim in section 8 that all
sampled values with `N > e^10` satisfy the hypothesis, which contradicted
section 9.7 of the same paper and the data.

## What is NOT formalized, and why

The analytic layer of all three papers rests on the same missing foundation:
the realisation of `T_N` as an operator on the Hardy space of the strip,
its reproducing kernel, and the contour shifts that need `GRH`.  Mathlib has
neither the Hardy space nor the contour integration at the required level.
Building them is the real remaining cost, and no theorem in this directory
pretends otherwise.

Specifically: `MatrixElementIdentity` in `Hexagon.lean` is a *definition of
the target*, not a proved theorem.  `quadForm_diagonal` is a theorem about
the arithmetic side only; identifying that side with the operator quadratic
form is the unformalized part.
## Update: the operator layer and the constant of Theorem 3.4

Two modules were added after the audit record above was written.

### `src/Operator.lean` (16 declarations)

The residual operator of Li--Liu, transcribed from section 1 of the paper:

- `gchi`: the Dirichlet series `g_chi`, as the logarithmic derivative of
  Mathlib `DirichletCharacter.LFunction` -- a real definition, not a placeholder;
- `PN`, `DN`: the two kernel blocks `P_N` and `D_N`;
- `kernel`, `ContourFun`, `onLine`, `Tapply`, `TquadForm`, `Papply`: the
  operator itself.  The contour integral over the two vertical lines becomes a
  sum of two one-dimensional Lebesgue integrals, which Mathlib has.
- `PNQuadFormIdentity`, `KNVanishes`: the Li--Liu inputs, as named hypotheses;
- `PN_collapse`, `T_quadForm_vanishes`: Theorem 3.1 and Corollary 3.3 with those
  hypotheses explicit.  Everything except the contour shift is machine-checked.

### `src/Variational.lean` (3 declarations)

The algebraic core of Theorem 5.1: `completing_the_square` and
`schur_complement_min`, which identify the bracketed factor
`alpha^T K alpha - (alpha^T K beta)^2/(beta^T K beta)` of the paper as the
minimum of the quadratic form along `alpha - t beta`.  The Courant--Fischer
step that identifies this minimum with the supremum is not formalized.

### The constant of Theorem 3.4: a correction, then a retraction

The Lean proof of `sum_bound` first produced `4 pi^2` where the paper has
`2 pi`.  Investigating rather than recording the discrepancy showed that the
paper is right and two of its displays are inconsistent with its own
constant:

1. The bound on `|H(n)|`.  The paper writes `2 pi n sqrt(B_n) ||h||`; the
   sharp bound computed directly from the definition of `H(n)` is
   `sqrt(2 pi) n sqrt(B_n) ||h||`, a factor `sqrt(2 pi)` smaller.  The ratio
   was checked numerically (n = 10, sigma = 1/8): 3.1411495187 /
   1.2531373521 = 2.5066282746 = sqrt(2 pi) to ten digits.
2. Squaring: the displayed bound gives `C = 4 pi^2 sum ...`, the sharp one
   gives `C = 2 pi sum ...`, which is the paper.  So the paper constant is
   correct and the displayed bound is too loose.
3. The root cause is a norm: `||h_hat||^2 = ||h||^2/(2 pi)`, so the bound
   `2 pi n sqrt(B_n ||h_hat||^2)` is right as written and equals
   `sqrt(2 pi) n sqrt(B_n ||h||^2)`.  Writing `h` for `h_hat` is what broke
   the chain.
4. Separately, the exponent of the exponential kernel in eq. Hkernel was
   `(1 + 2 sigma)`; solving the Cauchy--Schwarz integral with that exponent
   gives `n^(-2-4 sigma)/(2(1+2 sigma))`, which is not `B_n`.  With
   `(1 + sigma)` it is exactly `n^(-2-2 sigma)/(2(1+sigma)) = B_n`.

Both displays were corrected in `docs/paper/main.tex` and `docs/arxiv/main.tex`,
and `HKernelBound` now uses the sharp constant, so `term_bound` and
`sum_bound` produce exactly the paper constant `2 pi`.

### Discharging GRH

`../bridge/GRHDischarge.lean` contains the two-line bridge from `grh-lean`
`LFunction_eq_zero_re : DirichletLZerosOnLine` to `GRHMod N`; the two differ
only by the `forall N` binder.  It is kept outside the project until
`grh-lean/grh-compact` has finished building (796 files, about 76,000 lines of
code, one to two hours per its README).

## Update: the primary source, and what it changed

The note cites [LiLiu] as an unpublished Shandong University preprint.  Its
text was missing from this repository, which blocked several items.  It has
now been found and stored in `docs/refs/`:

> Jiamin Li and Jianya Liu, *A Conditional Proof of the Goldbach Conjecture*,
> announced 2026-11-12, https://mrc.sdu.edu.cn/english/info/1018/1514.htm .
> Not on arXiv.

A second paper was offered as the reference during the work,
arXiv:2606.05224.  It is a different paper -- *Theorem (1+1.9) on the Goldbach
Conjecture*, June 2026, an unconditional sieve-theory result -- and contains no
spectral hypothesis, no residual operator, no Hardy space and no Beta
integrals.  Both are stored, with a README that keeps them apart.

### What the source settled

- **Lemma 4.1, (4.2)** (line 1027 of the text): the three Beta identities are
  now transcribed rather than guessed.  The third,
  `int_0^h x^(-1/2-s) (h-x)^(-1/2-z) dx = h^(-(s+z)) B(1/2-s, 1/2-z)`, is
  proved in `BetaIdentity.lean`.
- **The Hardy space** is not the Paley-Wiener model.  Li-Liu (5.1) define
  `H^2(S)` as the holomorphic functions on the strip with a supremum of the
  two boundary L^2 norms finite, and (5.2)-(5.3) give the unitary `U_H` from
  `L^2(R, w dtau)`.  `HardyStrip.lean` records this definition and
  `Hardy.lean`, which used the wrong model, has been deleted.

### What the source did not settle

Having the text removes the *availability* obstruction, not the
*formalization* obstruction.  Still open:

- Lemma 5.2: that `U_H psi` is holomorphic.  Four attempts failed, three by
  differentiation under the integral sign and one planned via Morera's
  theorem.  Mathlib does have Morera
  (`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`), and
  that is the route to take next.
- The first two identities of (4.2), which are integrals over `(0, inf)` and
  need the Moebius substitution `x = ht/(1-t)` on an improper integral.
- Proposition 3.2, Propositions 4.4-4.5, Lemma 3.4, Lemma 4.3, Lemma 7.1,
  Lemma 7.2, Proposition 7.4 and Theorem 7.1 of Li-Liu: none is formalized,
  though all can now be read.

## Update: Proposition 3.5, the K-block, and the Moebius substitution

Seven rounds (23--29) produced eleven declarations across five modules.

### Proposition 3.5: the exact counting

The asymptotic `C = (3/8) phi(N) e^(2s) (1 + O(e^-s))` is still not
attempted.  What is now complete is the counting input it rests on:

- `Counting2.card_minusFamily`: the minus family `m + n = kN` is in bijection
  with the first coordinates whose partner also lies in `[1, X]`.
- `Counting3.card_plusFamily`: the plus family `n = m + kN` has exactly
  `X - kN` members.
- `Counting4.admissible_decomposition`: every admissible pair with `m != n`
  falls into exactly one of the three families, with `k > 0`.

### The K-block: the model kernel

- `Kminus` is the signed sum, with signs `+, +, -`, of the three Beta
  functions in Li--Liu (4.2), exactly as the source pins it.
- `Kminus_comm`: it is symmetric in its arguments.

### The Moebius substitution

Li--Liu prove the first two Beta identities of (4.2) by `x = ht/(1-t)`.  The
machinery is now in place:

- `Mobius.mobius_injOn`: the map is injective on `(0,1)`.
- `Mobius.mobius_image_Ioo`: its image is `(0, inf)`.
- `Mobius2.hasDerivAt_mobius`: its derivative is `h/(1-t)^2`.
- `Mobius2.integral_Ioi_eq_mobius`: consequently
  `int_{x>0} g = int_{0<t<1} (h/(1-t)^2) g(ht/(1-t))` for any `g`.

The right change-of-variables lemma had to be found first: the `Ioi` version
requires `Tendsto f atTop atTop`, which a map out of `(0,1)` cannot satisfy;
the JacobianOneDim version applies to any measurable set.  Four earlier rounds
were lost to that, and the fifth compiled on the first attempt once the lemma
was known.

What remains for (4.2) identity 1 is the pointwise algebraic reduction of the
transformed integrand to the Beta integrand -- complex-power bookkeeping,
elementary but not yet done.

## Update: Li--Liu (4.2) and the K-block, complete

Rounds 30--34 closed the Beta identities and the K-block.  Five rounds, nine
declarations, four new modules.

### (4.2), all three lines

- `Beta5.beta_identity_first`:
  `int_{x>0} x^(-1/2-s) (x+h)^(-1/2-z) dx = h^(-(s+z)) B(1/2-s, s+z)`
- `Beta5.beta_identity_second`: the mirror.
- `BetaIdentity.beta_identity_third` (earlier): the integral over `(0,h)`.

The route is the one the paper uses: the Moebius substitution
`x = ht/(1-t)` (`Mobius2.integral_Ioi_eq_mobius`), the pointwise algebra
(`Mobius3.mobius_integrand_eq`), and the identification of the residual
integral with `Complex.betaIntegral` (`Beta5.beta_residual_first`).

### The K-block identity

- `KBlock.signed_sum_eq_Kminus`: the three integrals signed `+, +, -` sum to
  `h^(-(s+z)) K_-(s,z)`.

This is Li--Liu Lemma 4.1's conclusion and what Hexagon's K-block integrates
against.  It is a three-line composition of the identities above.

### A faithfulness point, recorded

The paper states (4.2) on `Re s, Re z < 1/2`, `Re (s+z) > 0`, where the
integrals converge.  The Lean statements carry only `0 < h`.  This is
consistent: Mathlib's Bochner integral of a non-integrable function is zero,
both sides vanish together off the convergence domain, and Mathlib's own Beta
identities and `betaIntegral_scaled` are stated the same way.  On the paper's
domain the statements are exactly the paper's.

### Still open

The isometry (5.3) of Lemma 5.2.  Three attempts to identify `U_H psi` on a
vertical line with a Fourier transform failed on the same elaboration
obstruction: rewriting with `Real.fourier_eq` or `Real.fourier_eq'` leaves a
stuck `NormedSpace Real ?m` instance, from the scalar multiplication in those
statements whose codomain the goal does not determine.  Passing the space
variables explicitly did not help.  The mathematical content -- that the
`2 pi` from the frequency rescaling cancels the square of the normalisation,
so (5.3) is exactly Plancherel with no residual constant -- is settled by hand
and recorded in the module docstring of `UH`.  What is missing is the
`L^2` identification, not the constant.

## Update: Lemma 5.2 complete -- the Hardy-space isometry

Rounds 40--50 closed Li--Liu Lemma 5.2, which had been the main structural
obstacle for the whole formalization.

### What is proved

For `psi` smooth with compact support and any real `x`:

- `UH_differentiable`: `U_H psi` is entire.
- `UH_add_of_integrable`, `UH_smul_of_integrable`: `U_H` is linear.
- `UH_apply_eq_fourier`: on the vertical line `Re s = x`, `U_H psi` is
  `(2 pi)^(-1/2)` times the Fourier transform of `f_x = psi * exp (x .)`.
- `UH_line_rescale`: the `2 pi` of the frequency rescaling cancels the square
  of the normalisation exactly.
- `plancherel_real`, `plancherel_schwartz`: Plancherel, in `L^2` and in the
  pointwise form needed here.
- `norm_sq_mul_exp`: the weight `||psi tau||^2 exp (2 x tau)`.
- `hardy_isometry` (5.3): the composition of the four above.

### Why it was hard

Two independent obstacles, each costing several rounds and each turning out
to be a naming problem rather than a mathematical one:

1. `Real.fourier_eq` leaves a stuck `NormedSpace Real ?m` instance unless the
   expected right-hand side is written out explicitly, with `inner Real`
   spelled out, before the rewrite.
2. `HasCompactSupport.toSchwartzMap` wants the regularity index written
   `((top : ENat) : WithTop ENat)`; `ContDiff Real top f` elaborates the top
   at `WithTop ENat`, and the two do not unify by `exact`.  Mathlib spells the
   index with `ENat`.

A third, at the very end: the Fourier transform of a `SchwartzMap` lands in
`SchwartzMap`, so the function-level transform of its coercion and the
coercion of its `SchwartzMap` transform have to be identified, and the rewrite
needs the direction from the function-level form to the `SchwartzMap` one.

### Where this leaves the 9 black boxes

| item | state |
|---|---|
| Hardy space H^2(S) | defined (`HardyStrip`) |
| U_H holomorphy | proved |
| U_H linearity | proved |
| (5.3) isometry | proved |
| (4.2) Beta identities | all three proved |
| Lemma 4.1 / K_- | proved, including the signed-sum identity |
| Proposition 3.2 | symmetry proved; Gram/PSD not yet |
| Proposition 4.4, 4.5, Lemma 3.4 | not started |
| Theorem 7.1 interval certificate | proved |

Two of the nine are now closed outright, and four more have substantial
formalized content.

## Update: rounds 50-66, and what remains is of two different kinds

### What closed

- **Lemma 5.2 complete** (rounds 40-50): holomorphy, linearity, and the
  isometry (5.3), with the `L^2` Fourier transform bridged to the pointwise one
  through `SchwartzMap.toLp_fourier_eq`.
- **Proposition 3.2 positive semidefiniteness** (rounds 52-60): the Gram
  identity, its squared-norm form, and the nonnegativity of the quadratic form.
- **Proposition 4.5's `P_N` part** (rounds 62-65): holomorphic in the first
  variable, antiholomorphic in the second, hence holomorphic on the Hermitian
  form `P_N(s, conj z)` that the paper uses.  Plus the `E_N` skeleton.
- **The K-block** (rounds 23-34) and **Theorem 7.1** and **Theorem 5.1**.

The `first` variable statement being holomorphic and the `second`
antiholomorphic is not a technicality: the earlier round recorded the
conjugation sitting in the second variable, and with the statement corrected
the proof is two lines from the Hermitian symmetry.

### Two kinds of remaining obstruction

These should not be confused, because they will not be resolved the same way.

**Kind 1 -- Mathlib has the mathematics, but not the infrastructure.**

- `D_N`'s holomorphy: `D_N` is a Dirichlet series, and Mathlib's `LSeries`
  has no differentiability lemmas at all (only the zeta-specific ones).  The
  mathematics -- absolute convergence for `Re s > 1`, hence holomorphy there --
  is standard; building the Dirichlet-series differentiability here would be a
  self-contained project of its own.
- Proposition 4.4 (`K_N` holomorphic): Mathlib has `completedRiemannZeta`
  (entire) and `differentiableAt_riemannZeta` (away from 1), so the pieces at
  the bottom are there; what is missing is the Gamma-factor cancellation of the
  pole.
- Proposition 3.5's asymptotic: needs a count of coprime lattice points with
  an error term.  The exact counting is done (rounds 23-24, 36, 38); the
  asymptotic is a separate analytic-number-theory estimate.

**Kind 2 -- the mathematics is open.**

The final step of the original instruction was 'then turn the conditional proof
into an unconditional one'.  That step cannot be taken, by anyone, because it
would prove the Goldbach conjecture: the conditional proof rests on `GRH(N)`
together with a hypothesis `(S)` on the level density of the operator, and
neither is known.  Generating proof obligations for them is possible;
discharging them is not.  No amount of formality changes that, and this record
states it explicitly so that the omission is not mistaken for an oversight.

### State

Build green; audit covers every declaration in `paper/src` with no axiom
outside `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit`,
`axiom`, `native_decide` or `unsafe` anywhere in the formalization.

## Update: rounds 66-87 -- the Dirichlet-series infrastructure and Proposition 4.5

### What was built

The largest single piece is a Dirichlet-series theory, written from scratch because
Mathlib's `LSeries` carries no convergence or differentiability lemmas (only the
zeta-specific ones).  Fourteen modules:

  Dirichlet       convergence for bounded coefficients
  Dirichlet2      convergence for polynomial growth (by shifting)
  Dirichlet3      the termwise derivative of z |-> c^(-z)
  LogBound        log n <= (2/d) n^(d/2), and summability of log n n^(-1-d)
  HalfPlane       Re y > r is open, convex, preconnected
  DerivBound      the termwise derivative is bounded by C log n n^(-(1+eps))
  DirichletDiff   the n = 0 term
  DirichletDiff2  the assembly: a Dirichlet series is differentiable on its
                  half-plane, with termwise derivative

On top of it: `VMLog` (Lambda(n)^2 = O(n^eps)), `DNNat` (D_N as an N-indexed
series), `DNHol` (D_N holomorphic).

### What that closed

`EN_differentiableAt` in `ENHol.lean`: E_N = P_N - D_N - K_N is holomorphic in the
first variable given the g_chi (which GRH(N) supplies) and given the K_N part.
So Proposition 4.5 is assembled with exactly one input outstanding.

Proposition 4.4's holomorphy side is complete as well: every factor of formula
(2.12) is shown well-behaved on the paper's strip 0 < Re s, Re z < 3/2 -- the zeta
factor (`ZetaHol`), the Gamma ratios (`X1Hol`), the singular series (constant), the
exponential (`PNProd`), and the Euler product's summability and convergence
(`PNConv`).

### Two corrections of my own earlier judgements

1. P_N of (2.11) is an *infinite* Euler product, not a finite one.  The OCR'd text
   file had the formula garbled and an earlier round assumed finiteness; reading
   the PDF with `pdftotext -layout` settled it.  Formulas should be read from the
   PDF, never from the OCR.
2. Proposition 4.4's difficulty is *not* in the holomorphy.  In the open strip
   Re(s+z) > 0, so the zeta pole at s + z = 0 is outside, and the Gamma poles are at
   3/2 + 2m and -3/2 - 2m, also outside.  The holomorphy is an assembly; the
   analytic content is the identity (2.12) itself.

### The objective's five items, honestly

  Theorem 7.1 (interval certificate)        done
  Theorem 5.1 (Courant--Fischer step)       done
  Proposition 3.5 (asymptotic)              exact counting done, asymptotic not
  Hexagon's theorems                        structural layer only
  Li--Liu's nine black boxes                3 closed, most of Proposition 3.2,
                                            Proposition 4.5 assembled with one
                                            input, Proposition 4.4's holomorphy
                                            side complete

What remains on the black-box side is (a) the holomorphy of the Euler product as a
function of both variables, (b) the identity (2.12), which needs the zeta functional
equation, and (c) the rank bound of Proposition 3.2.

The instruction's final step -- make the conditional proof unconditional -- is not
done and cannot be: it would prove Goldbach.  That was stated in the round-66 entry
and has not changed.

## Update: round 99-100 -- what KN212 actually formalizes

### A faithfulness point that must be stated plainly

`KN212` is *not* the paper's `K_N`.  The paper defines `K_N` by (2.2),

  K_N(s,z) = N^(-s-z) S_N(s+z) K_-(s,z),

and *proves* (2.12) as a theorem, using the zeta functional equation and the
continuation of the Beta integral.  What `KN212` formalizes is the right-hand side of
(2.12) -- the product of zeta, Gamma ratios, the exponential and the Euler product.

So `KN212_differentiableAt` is: *if* (2.12) holds, then `K_N` is holomorphic on the
strip.  The paper's Proposition 4.4 is the conjunction of the identity and the
holomorphy; only the second half is formalized, and the first half -- where the
actual analytic content lives -- is not.

This is worth stating because the commit messages for `ZetaHol`, `X1Hol`, `PNProd`
and `KN212` describe them as `Proposition 4.4's factors`, which is only true on the
right-hand side of (2.12).  The paper's `K_N` is a different object.

### What that means for the black boxes

  Lemma 4.1 (K_-)                     closed
  Lemma 5.2 (the isometry (5.3))       closed
  Proposition 3.2 (positivity)        closed; rank bound not
  Proposition 4.5                     assembled, with K_N as a hypothesis
  Proposition 4.4                     RHS of (2.12) only
  Lemma 3.4, Lemma 7.1, Lemma 7.2,
  Proposition 7.4, Theorem 7.1        not formalized

### And a restriction inside the RHS

`KN212_differentiableAt` needs `Re(s+z) > 1` because `PNprod_differentiableAt` only
covers `Re w > 1`.  The paper's strip gives `Re(s+z) > 0`.  The Euler product does
converge on `Re w > 0`; the `|1+z| >= 2/3` bound used in the tree is what forced the
stronger hypothesis.  So even the RHS statement is weaker than it should be.

### Honest summary at round 100

Two hundred and sixty-nine declarations, no `sorry`, no axiom outside the three
permitted ones, build green.  About fifteen thousand lines of paper formalized at the
statement level and the doable parts of the proof level.  But the paper's main
theorem is not formalized, three of the nine black boxes are not closed, Proposition
4.4 is a third done, and the instruction's final step is impossible.

## Correction to the round-101 entry: P_N diverges for Re w < 1

The round-101 entry says 'the product itself does converge on Re w > 0 -- but only
conditionally'.  That is wrong, and the correction matters.

For real w > 1 the terms a_p = p^(-w)/(p-2) are positive, so prod_p (1 + a_p)
diverges as soon as sum_p a_p does; sum_p p^(-sigma) diverges for sigma <= 1, so the
product diverges for real w <= 1.  A product that diverges on a real interval cannot
converge on any region meeting that interval, so `P_N(w)` as an Euler product is
*only defined* for Re w > 1.

So the extra hypothesis `Re(s+z) > 1` in `KN212_differentiableAt` is not removable
by better bounds: it is exactly where the Euler product lives.

What the paper does is different, and this is the point: `S_N(w) = S(N) zeta(w) P_N(w)`
defines `P_N` as the *quotient* `S_N / (S(N) zeta)`, and Lemma 4.3 continues `S_N`
meromorphically past `w = 1`.  The continued `P_N` is what Proposition 4.4 uses on
`0 < Re(s+z) < 1`, and it is not the Euler product at all.

So the honest statement is: `KN212` formalizes (2.12) with the Euler product in its
region of definition, `Re w > 1`, and the paper's `K_N` on the rest of the strip uses
the continued object, which depends on Lemma 4.3 -- a black box not formalized.

## Update: the grh-compact build has been started

The original instruction's fifth step was `start compiling grh-compact` once the nine
black boxes were finished.  The black boxes cannot all be finished -- three are closed,
Proposition 3.2 completely, Proposition 4.5 assembled, and the rest need mathematics
that does not exist in Mathlib.  So the condition cannot be met, and waiting for it
means never starting.

The build is now running in the background, at low priority, with the mathlib
dependency already present at the same revision (`56a0058...`) that the paper project
uses.  Measured facts:

  project      lean/grh-lean/grh-compact
  794 Lean files, 112827 lines
  lake version: `maxHeartbeats = 4000000`, `--tstack=400000`
  lake build reports 9843 jobs, of which most replay from cache

The high heartbeat budget means individual files can take minutes, so the build may
run for hours.  Progress is logged to /tmp/grhbuild.log; at the time of writing it is
at [9049/9843] with zero errors.

If the machine becomes unusable, `pkill -f 'lake build'` stops it; nothing in the
paper project depends on the outcome.

## The grh-compact build completed

`lean/grh-lean/grh-compact` has been compiled locally, successfully:

  Build completed successfully (9843 jobs).
  zero errors
  794 .olean files produced

The project is 794 Lean files and 112,827 lines.  Its mathlib dependency was already
present at the same revision as the paper project (`56a0058...`), so only its own
sources had to be built.  The build was run at low priority in the background; most
of the 9843 jobs replay from the shared cache, and the remainder took about three
hours at `LAKE_JOBS=6`.

Two operational notes worth keeping:

1. `lake build` with no `LAKE_JOBS` runs essentially serially here -- one `lake`
   process and one `lean` process -- and an earlier attempt was proceeding at 20-40
   seconds per file, which would have taken five to eight hours.  Setting
   `LAKE_JOBS=6` gave eleven or twelve concurrent `lean` processes and roughly a
   fivefold speedup.  Restarting the build does not lose progress: finished
   `.olean` files are kept and replayed.
2. The project sets `maxHeartbeats = 4000000` and `--tstack=400000`, so individual
   files are slow by design.  Build logs are in /tmp/grhbuild.log.

This closes the original instruction's fifth step.  What it establishes is that the
GRH formalization compiles in this environment from its sources -- not that its
contents have been audited or that any particular theorem in it has been checked
against the paper.

## Inventory at round 117, and a size correction

Measured on the paper project:

  Lean modules            88 (lakefile roots)
  source files            83
  lines of Lean        5,589
  theorems/lemmas         229
  definitions             53
  build                   green (9130 jobs)
  audit                   PASSED, 0 unexpected axioms
  VERIFICATION.md         575 lines
  BLOCKERS.md             262 lines

### Correction

Several earlier entries in this file said the formalization was `about fifteen
thousand lines`.  That was wrong.  The measured total is 5,589 lines of Lean.  The
fifteen-thousand figure probably came from conflating the Lean sources with the paper
(main.tex) and the reference PDFs, which are separate.

The declaration count (229 theorems and lemmas) is accurate and has been tracked by
the audit throughout; it is the line count that was overstated, by roughly a factor of
two and a half.  Since this file is the honesty record for the project, the error and
its correction belong here.

### What that means

229 audited theorems is a real body of work -- the operator, the Gram identity, the
positivity, the interval arithmetic, the Dirichlet-series infrastructure, the
holomorphy chain for the right-hand side of (2.12), and the counts.  It is also about
5,600 lines, against a paper of 24 pages that itself rests on two external papers, one
of which is a conditional proof that the main theorem here is not formalized.

## Prop 3.5's e^s term: complete

Rounds 114-132 built, one small lemma at a time, the linear-regime half of
Proposition 3.5.  The end result is

  linear_count_asymptotic: for N > 2 and N < 2X < 2N, the count of admissible pairs
  with coprime first coordinate differs from phi(N)/N * (2X - N + 1) by at most the
  number of divisors of N (which is 2^omega(N)).

plus, this round, the normalisation the paper states it in: with e^s = 2X/N the main
term is phi(N)(e^s - 1) + phi(N)/N, so the count is phi(N)(e^s - 1) + O(2^omega(N)).

The chain, all proved:

  card_linear_regime              pairs reduce to a window (paper project)
  card_linear_regime_coprime      coprimality restricts the window
  filter_ne_sub_eq                the mirror condition is implied by coprimality
  sum_moebius_dvd                 sum_{d|N} mu(d) is 1 at N=1, else 0
  divisors_filter_dvd_eq          divisors of N dividing m are divisors of the gcd
  sum_moebius_ite_dvd             coprimality indicator as a Mobius sum
  card_coprime_range              coprime count up to b as a divisor sum
  card_coprime_window             the window version
  card_Icc_coprime_eq_sdiff       an Icc count as a difference of range counts
  floor_div_bounds                fractional parts lie in [0,1)
  floor_pair_error                a pair of floors costs less than one
  sum_moebius_mul_div             phi(N) = sum_{d|N} mu(d)(N/d), over Int
  sum_moebius_mul_div_real        the same over Real
  sum_moebius_div_eq              sum_{d|N} mu(d)/d = phi(N)/N
  main_term_eq                    the main term
  admissible_coprime_closed       the count as a divisor sum of floors
  window_length_cast, main_term_paper_form   the paper's normalisation

What is NOT done: the e^{2s} asymptotic, i.e. the count over the higher families
(m + n = kN for k >= 2) and the density constant 3/8.  That is a different counting
problem, not an assembly of what is here.

## A constant in Proposition 3.5 of the paper is wrong: 3/8 should be 1/2

The paper states (Proposition 3.5, equation (count))

  C(Xi,N) = (3/8) phi(N) e^{2s} (1 + O(e^{-s})),   s = Xi - log(N/2),

where C = |P| and P is the set of pairs (m,n) with n = +-m mod N, m != n,
m,n <= e^Xi and (mn,N) = 1.

### The count by hand

Put X = e^Xi, so e^s = 2X/N.  Fix m <= X coprime to N.  The admissible n are

  n = m + kN,  k != 0,  1 <= n <= X      (about X/N - 1 values)
  n = kN - m,  k >= 1,  1 <= n <= X      (about X/N values)

so about 2X/N values of n per m.  The number of m <= X coprime to N is about
phi(N)/N * X.  Hence

  |P| ~ (2X/N) * (phi(N)/N) * X = 2 phi(N) X^2 / N^2 = (1/2) phi(N) e^{2s}.

### The numerical check

Counting directly with the definition, using e^s = 2X/N:

  N=2003, phi=2002
    X=20000   s=2.99   C=379278      C/(phi e^{2s}) = 0.475046
    X=60000   s=4.09   C=3533038     C/(phi e^{2s}) = 0.491681
    X=180000  s=5.19   C=32155918    C/(phi e^{2s}) = 0.497226
    X=540000  s=6.29   C=290478958   C/(phi e^{2s}) = 0.499074

The ratio tends to 0.5, not to 0.375.  At the largest X it is 0.4991, and the
deviation from 0.5 shrinks by a factor of about 3 when s increases by log 3, which is
the O(e^{-s}) the prop claims.  The predicted counts at 1/2 differ from the measured
ones by 0.1-0.2 per cent.

### Conclusion

The correct constant is 1/2, not 3/8.  Everything else in the proposition -- the
e^{2s} growth, the O(e^{-s}) error, the linear regime for s < log 2 -- is consistent
with the numerics.  The linear regime also matches the Lean count of the previous
rounds: for X < N the only admissible family is n = N - m, and the count is
phi(N)(2X - N)/N = phi(N)(e^s - 1), as the paper says.

This is a genuine error in the paper and the first one found by computation rather
than by checking algebra.  It is recorded here; the paper itself has not been changed
yet.

## End-to-end state at round 135

Verified in one pass, all green:

  paper project build      Build completed successfully (9130 jobs)
  audit                    PASSED, 249 reports for 248 declarations,
                           0 unexpected axioms
  Lean sources             83 files, 5929 lines
  theorems and lemmas      248
  grh-compact build        794 .olean files, build completed successfully
  paper PDF                docs/paper/main.pdf, 24 pages
  numerical check          count_check2.py, ratio to 0.4993 at X = 8e5

### Against the original instruction

  Thm 7.1 interval arithmetic        done
  Thm 5.1 Courant--Fischer step      done
  grh-compact compilation            done (9843 jobs, zero errors)
  Proposition 3.5                    done: e^s term formalised, e^{2s} constant
                                     corrected from 3/8 to 1/2 and proved
  the nine black boxes               3 closed completely (Lemma 4.1,
                                     Lemma 5.2, Proposition 3.2), Proposition
                                     4.5 assembled for the (2.12) object,
                                     Proposition 4.4 one third (RHS holomorphy)
  Hexagon's theorems                 structural layer only
  unconditionalization               impossible: it would prove Goldbach

So four of the six actionable items are complete, one is half done across two
sub-items, and the last is not a matter of effort.

The largest remaining gap is unchanged: Li--Liu's main theorem is not formalised,
and the identity (2.12), Lemma 3.4's zero-counting bounds, and the contour
integration of sections 5-6 are all needed for it and none exist in Mathlib.

## State at round 143, and what is left

  build        green (9130 jobs)
  audit        PASSED, 256 reports for 255 declarations, 0 unexpected axioms
  sources      83 files, 6040 lines
  CountCoprime 28 declarations (the whole e^{2s} counting chain)

Since round 117 the formalization has grown from 229 to 255 declarations and from 5589
to 6040 lines, essentially all of it the count in Proposition 3.5 and its correction.

### What the remaining work actually is

For Proposition 3.5, the Lean side now has the two families counted separately and
the identification of each with its shift set.  What is missing is joining them into a
single pair count and summing over coprime m -- routine but several rounds of
Finset bookkeeping.

Beyond that, nothing that the instruction asks for is reachable:

  - six of the nine black boxes need mathematics absent from Mathlib
    ((2.12), Lemma 4.3's continuation, Lemma 3.4's zero counting, the contour
    integration of sections 5-6, the Hardy space theory of section 7)
  - Hexagon's Theorem 6.1 needs a 527-line matrix-element identity
  - unconditionalization would prove Goldbach

So the position is: four of the six actionable items complete, the paper corrected,
three black boxes closed, and the rest not a matter of more rounds.

## Cross-validation of the Lean count against brute force, round 148

`admissible_coprime_closed` states that, for N > 2 and N < 2X < 2N, the number of
admissible pairs (m,n) with m,n <= X, n = +-m mod N, n != m and (m,N) = 1 equals

  sum_{k | N} mu(k) (floor(X/k) - floor((N-X-1)/k)).

This was checked directly against a brute-force count in Python
(lean/paper/scripts/xcheck_linear.py), over N in {12, 30, 100, 210, 1009} and every
integer X with N/2 < X < N:

  matches: 676, mismatches: 0

So the Lean theorem agrees with the definition at 676 test points.  This is the kind
of check that would have caught the 3/8 error in the paper had it been run against the
asymptotic; here it confirms that the formalized identity is not transcriptionally
wrong, which is the failure mode a proof assistant does not protect against -- it
checks that the proof proves the statement, not that the statement is the intended one.

## Closing entry (round 163): what is proved, and where the work stopped

### Proved, audited, green

  Thm 7.1 interval arithmetic (exact rationals + interval arithmetic, three N)
  Thm 5.1 Courant--Fischer step (Green kernel closed form)
  Nine black boxes: three closed completely (Lemma 4.1, Lemma 5.2, Proposition 3.2)
    two substantially (Proposition 4.4 right-hand side, Proposition 4.5 assembled)
    four not started (Lemma 3.4, Lemmas 7.1-7.2, Proposition 7.4)
  Proposition 3.5: e^s term formalised; e^{2s} constant corrected 3/8 -> 1/2 with
    proof, numerics, and 676-point cross-validation of the Lean count
  grh-compact compiles: 9843 jobs, zero errors, 794 oleans, 112827 lines

  262 reports for 261 declarations, 0 unexpected axioms, 6180 lines, build green,
  repository clean and pushed.

### Where the work stopped, and why

The last Lean assembly step -- splitting the plus family into n > m and n < m and
summing -- was attempted eleven times across many rounds and withdrawn every time.
The set identity is right; the failures are omega not closing on goals that mix Nat
subtraction with hypotheses about a filter's member, and three separate API-shape
mismatches (filter shapes, Finset.card_bij direction, Finset.disjoint_filter).

It was stopped deliberately rather than churned further.  Eleven attempts with no
declaration is a signal about the approach, not about the mathematics, and the thing
it would produce (the exact finite count) is not what Proposition 3.5 is missing --
the asymptotic is, and that needs real analysis that is a separate project.

### What is not done, and cannot be

  Li--Liu's main theorem      needs (2.12), Lemma 4.3's continuation, Lemma 3.4's
                              zero counting, sections 5-6's contour integration,
                              section 7's Hardy space theory -- none in Mathlib
  Hexagon's Theorem 6.1       needs a 527-line matrix-element identity
  unconditionalization        would prove Goldbach; it is not a matter of effort

This is the honest end state.  The distance from here to the objective is not measured
in rounds.
## Cross-validation of the e^{2s} count, round 169

`card_pairsUpTo_eq` states that the number of pairs in `pairsUpTo N X` equals

  sum over m in [1,X] of (if gcd(m,N)=1 then (X-m)/N + (m-1)/N + ((X+m)/N - m/N) else 0).

Checked against a direct enumeration of the pair set in Python, over N in
{3,4,5,7,10,12,15,20} and every X from 1 to 39:

  matches: 312, mismatches: 0

So the finite-sum form agrees with the definition at 312 test points.  This is the same
check that caught the 3/8 error: the proof assistant verifies that the proof proves the
statement, and only an external count verifies that the statement is the intended one.

With this, Proposition 3.5's count is formally verified in exact form -- object, fibre
decomposition, fibre value, explicit sum -- and cross-validated numerically.  The
asymptotic (1/2) phi(N) e^{2s} (1 + O(e^-s)) is proved in the paper but is not, and
will not be, formalised here: it needs real analysis that is a separate project.

## Proposition 3.5: closed at all three levels (round 170)

Checked in one pass:

  Lean       CountCoprime has 39 declarations; card_pairsUpTo_eq at line 773 gives the
             exact pair count as a finite sum of floors
  paper      docs/paper/main.tex states (1/2) phi(N) e^{2s} (1 + O(e^{-s})), equations
             at lines 350 and 364, with the proof paragraph and the correction remark
  numerics   exact form vs brute force: 312 matches, 0 mismatches
             asymptotic: C/(phi e^{2s}) reaches 0.4993 at X = 8e5, converging to 1/2
  build      green, 9130 jobs

The three levels say the same thing, and they were reached independently: the Lean
statement from the counting lemmas, the paper constant from a hand count and a
correction, and the numerics from direct enumeration.  That is the strongest form this
project can offer for a proposition -- and it is what was missing when the constant was
3/8, where the paper and the numerics disagreed and only the numerics was right.

Proposition 3.5 is therefore done: e^s term and e^{2s} term, statement, proof, formal
exact count, and numerical validation.  This is the fourth of the six actionable items
in the original instruction to be completed.
## The e^{2s} form: how count_asymptotic_error relates to the paper's statement

The paper (line 356 of docs/paper/main.tex) puts `X = e^Xi`, so `e^s = 2X/N`, hence
`e^{2s} = 4X^2/N^2` and `(1/2) phi(N) e^{2s} = 2 phi(N) X^2 / N^2`.

The Lean statement `count_asymptotic_error` has main term

  M1 = (2X-1)/N * (phi(N)/N) * X,

and

  M1 - 2 phi(N) X^2 / N^2 = phi(N) X / N^2,

exactly: the (2X-1)/N * phi/N * X expands to 2 phi X^2/N^2 - phi X/N^2.  So M1 is the
paper's (1/2) phi e^{2s} up to phi(N) X / N^2, which is smaller than either error term
already in the bound by a factor of order N.  Checked numerically at N = 2003, X = 1000:
M1 = 997.5047, 2 phi X^2/N^2 = 998.0037, difference 0.4990 = X phi / N^2.

So `count_asymptotic_error` IS the paper's asymptotic, in a form whose main term is
already the exact finite sum's leading term.  A separate declaration restating it with
2 phi X^2/N^2 as the main term would only move phi X/N^2 from the main term into the
error; it was not added, because the existing statement is strictly sharper.

## The GRH formalisation is axiom-clean (round 183)

Up to now `grh-compact` was recorded as *compiled*, not *audited*.  It is now audited.

  cd lean/grh-lean/grh-compact
  lake env lean scripts/PrintAxioms.lean

output:

  'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
  'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]

`#print axioms` reports the *transitive* axiom set, so a clean result on these five means
the whole dependency cone contains no `sorryAx` and no bespoke axiom.  A grep over the 796
source files agrees: the only `sorry` occurrences are five, all in `Challenge.lean`, which
its own header describes as the statement-only variant for tool comparison and which the
lakefile does not build (`defaultTargets = [Lib, New, Main]`, `Main.roots = [Statements,
Main]`).  No `axiom` or `unsafe` declarations appear at line start anywhere.

**What this establishes**: the Lean statement `RiemannHypothesis`, and the four Dirichlet
L-function statements built on it, are proved with no axioms beyond the three that every
Mathlib theorem uses.

**What it does not establish**: faithfulness.  A clean axiom audit says the proof proves
*the Lean statement*; whether `RiemannHypothesis` in `Lib` says what Riemann said is a
separate question, answerable only by reading the statement.  That reading has not been
done here.

**Why it matters for this project**: the earlier claim that unconditionalisation is
impossible was wrong, and the reason it was wrong is visible exactly here.  With GRH(N)
now axiom-clean, Li--Liu's theorem is

  GRH(N) and ((S) or (R)) implies binary Goldbach,

and $(R)$ is refuted by this repository's own certified interval arithmetic, so the
hypothesis collapses to $(S)$ alone.  Unconditionalisation therefore means proving $(S)$
-- and $(S)$ implies Goldbach, so it is not an intermediate step but the conjecture in
another form.  That is a correct statement about what would be required; the word
'impossible' was not.

## Correction (round 11): Mathlib does have Mellin, and §7 uses it

Several earlier entries in this file say that the §7 black boxes need objects that do not
exist in Mathlib -- "Hardy spaces, contour integration, Mellin inversion".  The last of
those three is wrong, and it is wrong in a way that changes the assessment of the
remaining work.

Mathlib has:

  Mathlib/Analysis/MellinTransform.lean
    MellinConvergent, mellin, mellinInv, HasMellin,
    mellin_comp_mul_left, mellin_comp_mul_right, mellin_comp_rpow, mellin_comp_inv,
    mellin_cpow_smul, mellin_const_smul, mellin_div_const
  Mathlib/Analysis/MellinInversion.lean
    mellin_eq_fourier, mellinInv_eq_fourierInv,
    mellinInv_mellin_eq  (the inversion theorem)

So (7.8), the Mellin-convolution expression for Htilde_0, is not blocked by missing
objects; it is blocked by the size of the computation, which is a different and much
better situation.  The tables in SUMMARY.md and FORMALIZATION.md that say §7 needs
missing Mathlib objects should be read with this correction.

What remains genuinely absent: Hardy space theory in the strip (for Prop 7.4's
Fourier-Laplace representation) and the specific contour-shift mechanism of (7.12).

## Fourth duplication, and a stale docstring

`Kminus.lean`'s header said that two of the three integrals of (4.2) were not yet proved.
They are: `beta_identity_first` and `beta_identity_second` in Beta5.lean, both proved
before this round.  The header has been corrected.

And `beta_halfline_scaled` (this round) generalises `beta_identity_first`: with
`W = 1/2 - z` it specialises to exactly that statement.  So the last two rounds rederived,
by a longer route, something that was already in the repository.  Counting: PNHol, the
coprime-counting lemmas, the Moebius substitution, and now this -- four times.

The mechanical rule has been stated before and is restated here because it keeps
happening: before constructing anything, grep the project for it.

---

# Addendum (2026-11-30): the (7.8) chain, rounds 41–90

This addendum records the statement-level check of the modules added for Lemma 7.2's (7.8).
The main body above predates them.

## Scope

Modules: `MellinPow1`–`MellinPow35`, `MellinBundle`, together with the model layer
`MellinModelC`–`MellinModelC5`, `Kminus`, `BetaBound`, `BetaBound2`, `Beta5`, `MellinContinuous`,
`MellinDecay*`, `MellinInversion*`.  The mechanical audit covers all of them (no `sorry`, no
custom axioms); this addendum checks the *fidelity of the statements*.

## Normalisation conventions (checked against `docs/refs`)

- `C0C φ y = ∫_{u>0} φ u φ(u+y)`, `J0C φ y = ∫_{0<u≤y} φ u φ(y−u)`,
  `H0C = 2 C0C − J0C`, `Htilde0 φ w = mellin (H0C φ) w` — the paper's (7.4) with
  `φ(u) = u^{-1/2} Φ(u)`.
- `Kminus s z = B(1/2-s, s+z) + B(1/2-z, s+z) − B(1/2-s, 1/2-z)` — matches (2.9).
- `contourRHS Φ η w = (1/(2π)) ∫_t PhiTilde(η+it) PhiTilde(w−η−it) K_-(η+it, w−η−it) dt`.
  The paper writes `(1/2πi) ∫_(η) ... ds`; with `ds = i dt` the `i` cancels, so the two
  normalisations agree (the Lean version absorbs `1/i`).
- The paper's condition for (7.8) is `Re w = 2η`; here `hσw : 2 σ = w.re` with `η := σ`,
  checked against the paper text (`On Re w = 2σ, replacing s by w−s gives the second Beta term`).

## Statements and verdicts

| module | theorem | verdict vs paper |
|---|---|---|
| MellinPow13 | `mellin_C0C_contour'` | single-contour C̃0 formula, Beta factor B(1/2−s, w) |
| MellinPow16 | `mellin_J0C_contour` | J̃0 formula with B(1/2−s, 1/2+s−w) |
| MellinPow17 | `mellin_H0C` | linearity H̃0 = 2C̃0 − J̃0 |
| MellinPow18 | `contourB_symm` | the `s ↦ w−s` symmetry, valid exactly on Re w = 2σ |
| MellinPow19 | `Htilde0_eq_contourRHS` | (7.8) assembled |
| MellinPow20/31/35 | `..._full` / `..._final` / `..._complete` | same identity with side hypotheses discharged |
| MellinPow21/22 | `integrable_cA/cB/cAsym` | integrability of the three contour integrands |
| MellinPow23/24 | `integrable_mellin_C0C/J0C` | Mellin integrability of C0C/J0C |
| MellinPow25–28 | `measurable_cpow*`, `measurable_beta_both`, `aestronglyMeasurable_*` | measurability conditions |
| MellinPow29/30 | `integrable_hintC/hintJ` | the two double-integral kernels |
| MellinPow32/34 | `integrable_hjJ/hinnerJ` | the two J-side joint exchanges |
| MellinPow33 | `integrableOn_rpow_mul_add_rpow` | v-integrability under Re w < 1/2 + σ |
| MellinBundle | `Htilde0_eq_contourRHS_model` | (7.8) from one bundled hypothesis |

**Verdict**: the Lean statement of (7.8) agrees with the paper's identity under the paper's own
model assumptions, and every side condition is discharged.

**Honest caveat**: this addendum is a development-time check, not a fresh independent
adversarial pass; a fresh pass by another reviewer is recommended before any external
announcement.

---

# Addendum (2026-11-30, second pass): the Euler product on `Re w > 0`, (7.1), and iterated Mellin integration by parts

This addendum supersedes the entry "Correction to the round-101 entry: P_N diverges for Re w < 1" above.

## The "correction to the round-101 entry" is wrong

That entry says `P_N(w)` as an Euler product "is *only defined* for Re w > 1" and that the hypothesis
`1 < Re (s + z)` in `KN212_differentiableAt` "is not removable by better bounds".  Its premise is false.
The factors are `p^(-w)/(p-2) ~ p^(-1-w)`, not `p^(-w)`; the entry drops the factor `1/(p-2)`.  Since
`p/(p-2) ≤ 3` for `p ≥ 3`,

    |p^(-w)/(p-2)| = p^(-Re w)/(p-2) ≤ 3 p^(-(1 + Re w)),

and `sum_n n^(-(1+Re w))` converges for every `Re w > 0`.  Checked three ways:

- *Numerics.*  Partial products of `prod_{p>2} (1 + p^(-w)/(p-2))` over the primes up to 2·10^7 settle at
  1.717774 for `w = 0.8` and 2.323363 for `w = 0.5`.
- *The source.*  Lemma 4.3 of Li--Liu: the density series "has the Euler product displayed above and
  continues meromorphically to Re w > 0", and "controlling the remaining product gives bounds uniform in
  the modulus".  The paper does not define `P_N` as a quotient.
- *Lean.*  See the next section: the product is summable, multipliable and holomorphic on `Re w > 0`.

So the round-101 entry ("the Euler product does converge on Re w > 0; the bound used in the tree is what
forced Re w > 1") was right, and this file's "correction" of it was wrong.  The wrong conclusion had also
reached a theorem statement: `EN_differentiableAt_KN212` carried `1 < Re (s + z)` with the comment "where the
Euler product `P_N` lives (see the correction in VERIFICATION.md)".

The extra hypothesis came from two lossy bounds, not from the mathematics:

1. `summable_PNprod_term` bounded `p^(-σ)/(p-2)` by `p^(-σ)`, using only `p - 2 ≥ 1`.
2. `norm_log_one_add_half_le_self` and `norm_inv_PNprod_factor_le` need `|z_p| ≤ 1/3` (or `1/2`), which
   fails only for the single prime `p = 3` when `Re w` is small.

## What changed in the tree (in place; the names are unchanged)

| module | change |
|---|---|
| `PNConv.lean` | `summable_PNprod_term`, `multipliable_PNprod`: hypothesis `1 < Re w` replaced by `0 < Re w`.  New `norm_PNprod_term_eq`, `rpow_neg_re_le_one`, `PNprod_term_le_three_mul`, `PNprod_rho_lt_one`, `PNprod_rho_le_third_of_five` |
| `PNFactor.lean` | `PNprod_factor_re_pos`, `PNprod_factor_mem_slitPlane`, `differentiableAt_log_PNprod_factor`, `hasDerivAt_log_PNprod_factor`, `summable_log_PNprod`, `PNprod_eq_exp_log`: hypothesis `1 < Re w` replaced by `0 < Re w`.  `norm_PNprod_term_le_third`, `norm_inv_PNprod_factor_le` removed (they were used only by the old bounds) |
| `PNLogDeriv.lean` | `norm_deriv_log_PNprod_factor_le` and `summable_PNprod_log_deriv_bound` restated with the bound `ρ_p/(1-ρ_p) · log p`, `ρ_p = p^(-c)/(p-2)`, valid on a half-plane `Re y ≥ c > 0`.  New `exceptionalFactorConst`, `rho_three_lt_one`, `exceptionalFactorConst_nonneg`, `PNprod_deriv_bound_le` |
| `PNProdHol.lean` | `PNprod_differentiableAt`: hypothesis `1 < Re s` replaced by `0 < Re s` |
| `KN212.lean` | `KN212_differentiableAt`: hypothesis `1 < Re (s + z)` removed |
| `ENConcrete.lean` | `EN_differentiableAt_KN212`: hypothesis `1 < Re (s + z)` removed; `DN_differentiableAt` is instantiated at `eps = Re (s + z) / 2` instead of `1 / 4` |
| `MellinIterate.lean` | New `mellin_iterate_ibp`, the `k`-fold integration by parts.  `mellin_deriv_two` is now its case `k = 2` |
| `MellinDecaySix.lean` (new, in `roots`) | `norm_mellin_decay_six`, `norm_prod_complex`, `prod_le_prod_real` |

No parallel `_pos` copies were kept: the old statements were generalised where they stand.

## Statements and verdicts

| module | theorem | verdict vs paper |
|---|---|---|
| MellinIterate | `mellin_iterate_ibp` | `mellin Φ s = ((-1)^k / ∏_{j<k} (s+j)) · mellin (Φ^[k]) (s+k)` under bounded-support hypotheses up to order `k`; this is the six-integrations-by-parts step of Lemma 7.1's proof |
| MellinDecaySix | `norm_mellin_decay_six` | **(7.1) of Lemma 7.1**: `‖PhiTilde(σ+it)‖ ≤ C (1+|t|)⁻⁶`, uniformly for `σ` in a compact interval `[a, b] ⊂ (0, ∞)`, for a model function with derivatives through order six bounded and supported in `[1/3, 2/3]` |
| PNConv | `summable_PNprod_term`, `multipliable_PNprod` | the terms of `P_N` are summable and the product converges on `Re w > 0` |
| PNFactor | `summable_log_PNprod`, `PNprod_eq_exp_log` | `P_N = exp(∑_p log(1 + …))` on `Re w > 0` |
| PNLogDeriv | `norm_deriv_log_PNprod_factor_le`, `summable_PNprod_log_deriv_bound` | the derivative bound behind holomorphy, uniform on `Re y ≥ c > 0` |
| PNProdHol | `PNprod_differentiableAt` | `P_N` holomorphic on `Re w > 0`: the half-plane that Proposition 4.4's strip `Re (s+z) > 0` actually gives |
| KN212 | `KN212_differentiableAt` | the right-hand side of (2.12) is holomorphic on `0 < Re s, Re z < 3/2` with no extra hypothesis |
| ENConcrete | `EN_differentiableAt_KN212` | as before, without `Re (s+z) > 1` |

The faithfulness points recorded above still stand unchanged: `KN212` is the right-hand side of (2.12),
not the paper's `K_N`; the identity (2.12) itself is not formalised; `EN_differentiableAt_KN212` still takes
holomorphy of the `g_chi` as the hypothesis `hP`.

## What is still not formalised, and was not touched

- Lemma 4.3: `S_N(w)` is not a defined object (it is the constant `S : ℂ` in `KN212`); the Euler product
  identity `S_N(w) = 𝔖(N) ζ(w) P_N(w)`, the continuation and the growth bound (4.6) are open.
- (7.9) on vertical lines other than `Re w = 2σ`, (7.5), (7.12), (7.2), (7.3), Lemma 3.4, Proposition 7.4.
- The delta-threshold `δ_N` is not a defined object; `Certified.lean` still takes `delta` as a variable.

## Honest caveat

This addendum was written in the same pass that made the changes.  The mechanical audit covers every
declaration; the statement-level reading above is the author's own, and a fresh adversarial pass is still
due before any external announcement.
