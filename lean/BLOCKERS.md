# Technical blockers

A running list of places where the formalization is stuck on Mathlib API rather
than on mathematics, with what has been tried.  Written so that a later round
does not repeat the same dead ends.

## 1. `U_H psi` is holomorphic (Li-Liu Lemma 5.2)

**Statement.** For `psi` continuous with compact support, `s |-> int_tau psi(tau)
e^(s tau) dtau` is entire.

**Tried and failed.**

- `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (three times).  The
  sticking points: (a) the dominating function
  `tau |-> ||psi tau|| |tau| exp (C |tau|)` needs `HasCompactSupport` to be
  transported through `norm`, and `hsupp.norm` fails with a stuck `Filter.NeBot`
  instance; (b) `Continuous.integrable_of_hasCompactSupport` then cannot be
  applied to that dominating function; (c) the final assembly needed the
  neighbourhood filter over `ℂ` and did not elaborate.

**Route not yet tried.** Morera's theorem.  Mathlib has
`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`
(`Analysis/Complex/HasPrimitives.lean`, line 285): continuity plus vanishing
rectangle integrals gives differentiability.  The rectangle integral of
`U_H psi` is `int psi(tau) * (rectangle integral of e^(s tau)) dtau = 0`, so
only two things are needed: continuity of `U_H psi`, and Fubini over the
rectangle.  Continuity is the remaining blocker: no parametric-continuity
lemma for `intervalIntegral` was found
(`MeasureTheory/Integral/IntervalIntegral/` has no `ParametricIntervalIntegral.lean`).

## 2. `1 <= prod` over a `Finset` of `Real`

**Statement.** `1 <= prod_{p | N, p > 2} (p-1)/(p-2)`, needed for
`singularSeries N >= 2 C_2`.

**Tried and failed.** `Finset.one_le_prod` and `Finset.prod_le_prod` both fail
with a missing `MulLeftMono Real` instance, which is surprising because `Real`
is an ordered commutative ring.  A hand-written `Finset.induction_on` was
attempted and did not elaborate either (`unexpected token 'in'` in the product
notation, plus a stuck `Fintype` instance).

**Suggestion.** Prove it in `Nat`-valued form first (each factor is a rational
`(p-1)/(p-2) >= 1`), or use `Finset.prod_le_prod'` if that variant exists in
this Mathlib revision, or state the bound with `prod` replaced by an explicit
induction over `N.primeFactors.toList`.

## 3. The two improper Beta identities of (4.2)

**Statement.** `int_0^inf x^(-1/2-s) (x+h)^(-1/2-z) dx = h^(-(s+z))
B(1/2-s, s+z)` and its mirror.

**Requires.** The Moebius substitution `x = ht/(1-t)` carrying `(0, inf)` to
`(0,1)` inside a Lebesgue integral.  Mathlib has change-of-variables for
interval integrals, and the third identity of (4.2) (an integral over `(0,h)`)
is done via `Complex.betaIntegral_scaled`; the improper case has not been
attempted yet.

## 4. Prop 3.5's asymptotic

**Statement.** `C(Xi,N) = (3/8) phi(N) e^(2s) (1 + O(e^-s))`.

**Requires.** A count of coprime lattice points on the lines `m +- n = kN`
with an error term.  The family decomposition and the range of `k` are
formalized in `Counting.lean`; the count itself is not begun.

## 1a. Follow-up: the closest attempt at the holomorphy of `U_H`

A fourth attempt got much further by strengthening the hypothesis: `psi`
continuous, integrable, and supported in `[-R, R]`.  With the support bound
the exponential is dominated by `exp (||s|| R)`, so the dominating function
is a constant multiple of `||psi||`, which is integrable by hypothesis -- this
removes the integrability obstacle recorded above.

The proof then failed on four smaller points, all recorded here so the next
attempt starts where this one stopped:

1. `Integrable.mono'` wants the dominating function to have the *same*
   codomain as the integrand (here `Complex`), so a real-valued bound does not
   fit.  Use `Integrable.mono` (real bound) instead of `mono'`.
2. One `linarith` step in the support estimate did not close; the goal is
   `||psi tau|| * exp (||s0|| |tau|) <= exp (||s0|| R) * ||psi tau||` under
   `|tau| <= R`, which needs the product order argument spelled out.
3. `Complex.hasDerivAt_exp` composed with `w |-> w * tau` produced a term whose
   type mixes the `NormedAlgebra` instances of `Complex` and did not match;
   the derivative of `w |-> exp (w * tau)` is better obtained from
   `Complex.hasDerivAt_exp` applied after `hasDerivAt_id.mul_const` with the
   composition written as an explicit `HasDerivAt` of `(fun w => ...)`.
4. The final `HasDerivAt.const_mul _` did not match because `UH` carries the
   factor `(1 / sqrt (2 pi) : Complex)` outside the integral; `unfold UH` then
   `exact (hderiv s0).const_mul _` was tried in the wrong order.

None of these is conceptual.  The next round should rebuild the proof with
`Integrable.mono` and the derivative written as an explicit lambda, and expect
to close it.

## 1b. Follow-up: identifying `U_H` on a line with a Fourier transform

Goal: `(U_H psi)(x+it) = (2 pi)^(-1/2) * hat f_x (-t/(2 pi))` where
`f_x tau = psi tau * exp (x tau)`, which is the step that turns (5.3) into
Plancherel.

Attempted and withdrawn in one round.  Two findings:

- `Real.fourierIntegral` does not exist as a name in this Mathlib revision.
  The Fourier transform of a function is reached through the *typeclass*
  `FourierTransform E F` (`Analysis/Fourier/Notation.lean:34`), whose field
  `fourier` is what the `𝓕` notation denotes (`Notation.lean:55`).  To unfold
  `𝓕 f` for `f : Real -> Complex` one therefore has to go through the instance
  for `Real -> Complex` rather than through a definitional unfolding; the
  instance lemma was not located.
- The exponent identity `(x + it) tau = x tau + 2 pi i tau (-t/(2 pi))` is
  what makes the two sides agree, and it should be a one-line `ring_nf`
  after `push_cast`; the obstruction was purely the first point.

Next attempt should start by finding the `FourierTransform` instance for
`Real -> Complex` and the lemma that computes it, then unfold.

## 1c. Follow-up: the Fourier identification, second attempt

Found: the unfolding lemmas are `Real.fourier_eq` and `Real.fourier_eq'`
(`Analysis/Fourier/FourierTransform.lean`, in the `Real` namespace, lines
429-437), the latter reading

  Real.fourier_eq' f w = int v, Complex.exp (-2 pi i <v,w>) f v.

So the identification `(U_H psi)(x+it) = (2 pi)^(-1/2) hat f_x (-t/(2 pi))`
is one unfolding plus the exponent identity
`(x+it) tau = x tau + t tau i`.

It still did not elaborate: rewriting with `Real.fourier_eq'` leaves a stuck
`NormedSpace Real ?m` instance, because the statement uses a scalar
multiplication `•` whose codomain is not determined by the goal.  Explicitly
passing `(V := Real) (E := Complex)` did not help, which suggests the
obstruction is the `•` rather than the space variables.

Next attempt should either write the unfolding by hand from
`Real.fourierChar_apply` (as `fourier_eq'` itself does), or state the
identification for a general `E` with the `•` made explicit.

## 1d. The Gram representation of `P_N` (Proposition 3.2 positivity)

Two halves are proved: `PNGram3.PN_entry_expand` (one entry, with the
coefficient kept outside the character sum) and `PNGram2.sum_mul_sum_conj`
(the product of the two partial sums as a double sum).  What is missing is
the step that composes them, and it is entirely the *distribution*:

    sum_i sum_j c_i conj c_j ((2/phi) sum_chi F_ij)
      = (2/phi) sum_chi sum_i sum_j c_i conj c_j F_ij.

The distribution has now failed in four rounds.  The concrete symptom is an
`AddCommMonoid ?m` instance that cannot be resolved at the `Finset.sum_congr`
step, even with the character type annotated explicitly; `open Classical` (the
fix for the `Decidable` obstruction of an earlier round) does not help here.

The route that has not been tried: do the distribution with `conv` and
`Finset.mul_sum` one `∑` at a time, from the inside out, rather than asking
`rw` to find the right occurrence.  Stating the intermediate lemma in the
un-distributed form and composing with `Finset.mul_sum`-based lemmas directly,
instead of trying to get the goal into the distributed form, is the other
option.

## 1e. `P_N` holomorphy from the `g_chi` (Proposition 4.5, `P_N` part)

Withdrawn after one round.  Three independent elaboration points, of which
two are now understood:

1. `Differentiable.sum` / `DifferentiableAt.sum` apply to a sum of
   *functions* `∑ i, A i`, not to a function of the form `fun w => ∑ i, f w i`.
   The statement must be rewritten into the former shape (with `Pi.sum`
   providing the pointwise meaning) before the lemma applies.
2. The constant differentiability steps need their constants supplied
   explicitly: `differentiable_const (c := ...)`, and it does not chain as
   `differentiable_const.mul` without the argument.

The third point was the `funext`/`rw [PN_def', Finset.mul_sum]` step not
closing, which is the same distribution problem as the Gram identity but in
the other direction (pulling the constant out of the sum rather than pushing
it in).

The remedy that has worked repeatedly: prove the smallest composable
intermediate lemma, in the form that composes, before attempting the whole
statement.
## 1f. Dirichlet-series differentiability: the pieces found

Two rounds built the convergence half (bounded coefficients, then polynomial
growth) in `Dirichlet.lean` and `Dirichlet2.lean`.  For the differentiability
half the following are now located, which is most of the value:

- `hasDerivAt_tsum` and `differentiable_tsum`, both in
  `Mathlib/Analysis/Calculus/SmoothSeries.lean`: a series of differentiable
  functions with a summable bound on the derivatives is differentiable, and the
  derivative is the sum of the derivatives.  No locally-uniform-convergence
  argument needs to be written.
- `HasDerivAt.const_cpow (hf) (h0 : c ≠ 0 ∨ f x ≠ 0) :`
  `HasDerivAt (fun x => c ^ f x) (c ^ f x * Complex.log c * f') x`, in
  `Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean`.  With `f = -id` this gives
  the termwise derivative of `z |-> n^(-z)`.

What is left for `D_N`'s holomorphy:

1. the termwise derivative lemma (blocked only on a defeq wrinkle: `fun w => -w`
   versus `-id`; `Pi.neg_apply` should bridge them);
2. the summable bound `|a n| log n n^(-Re s)` on a vertical strip;
3. the assembly with `differentiable_tsum`.

So the remaining work is bounded and identified, unlike the two analytic-number-
theory items (Proposition 4.4's pole cancellation and Proposition 3.5's error
term), which need substantial new mathematics rather than assembly.
## 1g. Dirichlet-series differentiability: the assembly

All the ingredients are now in the tree:

- convergence, bounded and polynomial growth (`Dirichlet`, `Dirichlet2`)
- the termwise derivative (`Dirichlet3.hasDerivAt_cpow_neg`)
- the summable derivative bound (`LogBound.summable_log_mul_rpow_neg`)
- the half-plane as open / convex / preconnected (`HalfPlane`)

The assembly itself was attempted this round and withdrawn: it was written with
`sorry` in two places (the `n = 0` term of the termwise derivative, and the
`hasDerivAt_tsum_of_isPreconnected` call with its `hg'` bound) and `sorry` is not
allowed in the tree, so the file was removed rather than committed.  The audit
and the commit gate both reject `sorry`, which is the guard working.

What the assembly still needs, concretely:

1. the `n = 0` case of the termwise derivative, where `a 0 = 0` collapses both
   sides to the constant function 0;
2. the norm bound `|a n| log n n^(-Re y) <= C log n n^(-(1+eps))` on the
   half-plane, using `|a n| <= C n^eps` and `Re y > 1 + eps`;
3. the call itself, with `u n = C (log n) n^(-(1+eps))` summable by `LogBound`
   and `g n s` summable by `Dirichlet2`.

So this is bookkeeping that has been located, not mathematics that is missing.

## 1h. Why P_N's holomorphy cannot be pushed to Re w > 0 this way

`PNprod_differentiableAt` holds on `Re w > 1`, and Proposition 4.4's strip only
gives `Re(s+z) > 0`, so the theorem `KN212_differentiableAt` carries an extra
hypothesis.  Removing it was attempted and the obstruction is now understood; it is
not a missing lemma.

The tree's route to `P_N`'s holomorphy is

  P_N = exp(sum_p log f_p),   f_p = 1 + p^(-w)/(p-2),

via `Complex.cexp_tsum_eq_tprod`, which needs `Summable (log ∘ f)`.  That
summability uses `|log(1+z)| <= (3/2)|z|`, and `sum_n |z_n|` converges only for
`Re w > 1`.  So for `Re w < 1` the log series is *not* absolutely summable, and the
identity `cexp_tsum_eq_tprod` does not apply.

The product itself does converge on `Re w > 0` -- that is the content of the Euler
product theorem -- but the convergence is *conditional*: it comes from
`sum_p z_p^2` converging, not from absolute convergence.  Formalizing that needs an
Euler-product convergence theory of its own: the branching of `Multipliable` over
finite exceptional factors (`Multipliable.congr_cofinite`, which exists), plus the
second-order comparison.  That is a multi-round project, and it refines the
right-hand side of (2.12) -- which, as the round-100 entry records, is not the paper's
`K_N` to begin with.

So the extra hypothesis in `KN212_differentiableAt` stays, visibly.  Leaving it in
the signature is better than weakening the statement where nobody would see it.

## 1i. The coprimality indicator, and the exact two errors blocking it

The next step of Proposition 3.5's `e^s` term is

  [gcd(m,N) = 1] = sum_{d | N, d | m} mu(d),

obtained from `sum_moebius_dvd` by restricting the divisor sum to the divisors of the
gcd.  The restriction lemma to prove is

  divisors_filter_dvd_eq: N.divisors.filter (d |-> d | m) = (N.gcd m).divisors

It was attempted twice and withdrawn both times, with these exact errors:

1. `Nat.mem_divisors` on the left gives `d ∣ N ∧ N ≠ 0`, so in the reverse direction
   `rintro ⟨hdvd, -⟩` leaves `hdvd : d ∣ N` while the goal is the conjunction
   `d ∣ N ∧ N ≠ 0`; writing `⟨Nat.dvd_trans hdvd (Nat.gcd_dvd_left N m), hN.ne'⟩`
   reports `d ∣ N` where `d ∣ N ∧ N ≠ 0` is expected.  The shape of the goal after
   the two `Nat.mem_divisors` rewrites is not what the script assumed.

2. `sum_moebius_dvd` takes `0 < N`, not `N ≠ 0`, so passing `hg : N.gcd m ≠ 0`
   fails; it needs `Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left N m) hN`.

Both are fixable, and the second is a one-line fix.  They are recorded rather than
left as a vague 'did not close', because the earlier rounds lost time re-deriving
exactly this.

Progress in this stretch, for the record: `coprime_sub_of_coprime`,
`card_linear_regime_coprime`, and `sum_moebius_dvd` all landed.

## 1j. The residue-class count: blocked on nonlinear arithmetic, not on ideas

The next lemma for the e^{2s} count is

  card_filter_modEq_le: for r <= X, the number of n in [r, X] with n = r mod N is
  (X - r)/N + 1

The proof outline is settled: the set is the image of range ((X-r)/N + 1) under
k |-> r + kN, membership forward uses Nat.modEq_iff_dvd' (with r <= n) to get
N | n - r, and injectivity is Nat.mul_right_cancel.

It was attempted twice and withdrawn.  The failure is specific: after
`obtain ⟨k, hk⟩ := hdvd` one has `hk : n - r = N * k` and needs `k * N ≤ X - r`, and
`omega` cannot do it, because `N * k` is nonlinear in two variables.  The same wall
stops the goal `r + k * N = n`.

Two ways forward, both routine:

1. rewrite `hk` into a shape where omega treats `N * k` as an atom, or
2. use `Nat.le_div_iff_mul_le` and explicit `Nat` inequalities
   (`Nat.le_sub_of_add_le`, `Nat.add_sub_cancel`) instead of linear arithmetic.

This is the same pattern as the coprimality indicator two rounds before: the
statement is right, the arithmetic tactic is the wrong tool, and the fix is a rewrite
rather than an idea.  Recorded exactly so the next attempt does not rediscover it.

## 1k. The minus family in n-form, and its exact blockers

The last missing piece of the e^{2s} count is

  card_filter_add_mod_zero: #{n <= X : (m+n) % N = 0} = (X+m)/N - m/N,

to be obtained from card_minus_family by the bijection k |-> k*N - m, whose domain is
the k with m < kN <= X+m (filter_div_iff_mul).

Two rounds attempted it and it was withdrawn both times.  The blockers, exactly:

1. card_minus_family counts {k : m/N + 1 <= k} while filter_div_iff_mul relates
   {k : m/N < k and k <= (X+m)/N} to {k : m < kN and kN <= X+m}.  The two shapes do not
   line up, and a `rw` fails with exactly that mismatch; the bridge needs
   m/N + 1 <= k iff m/N < k plus k <= (X+m)/N iff k < (X+m)/N + 1, both omega but
   applied to a filter equality, which is where it went wrong.

2. `obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hmod` produces dependent-elimination
   failures ('Failed to solve equation 0 = match m + k, N with ...') because the
   modulus is not a literal.  Eliminating the divisor needs `Nat.dvd_iff_mod_eq_zero`
   in the other direction, or an explicit lemma about multiples.

Both are mechanical.  Recorded because this project's experience is that writing down
the exact shape mismatch is what makes the next attempt succeed on the first try (see
the coprimality indicator and the below-m count, both of which were closed that way).

## 1l. The final bijection, and why it kept failing

card_filter_add_mod_zero (the minus family in n-form) needs the bijection
k |-> k*N - m from {k : m < kN <= X+m} to {n <= X : (m+n) % N = 0}.

The filter-shape blocker is gone (filter_div_bridge).  What remains is that `obtain`
on the membership hypothesis fails with dependent-elimination errors:

  Tactic `cases` failed with a nested error: Dependent elimination failed:
  Failed to solve equation 0 = match m + k, N with ...

and in the surjectivity direction even `simp only [Finset.mem_range]` leaves a goal
mentioning List.range.loop.  So the simplifier is not reducing the range membership
the way the script assumes, and every downstream `obtain` then has a dependent type.

The reliable fix in this situation, used twice before in this project, is to stop
destructuring and instead name the pieces with `have` from the `Finset.mem_filter`
equivalence directly, or to use `Finset.mem_filter.mp`/`.mpr` rather than `simp only`
plus `obtain`.

Recorded because this is now the single blocking step, and because the failure is not
conceptual: it is that the simplifier's output shape does not match what `obtain`
expects, so the proof needs restructuring rather than a new idea.

## 1m. The final bijection: the direction was wrong

A concrete finding from the last attempt at card_filter_add_mod_zero: after the three
rewrites the goal is

  {k | m/N + 1 <= k ...}.card = {n <= X | (m+n) % N = 0}.card,

that is, the shift set is on the LEFT.  Finset.card_bij maps FROM the left set, so the
bijection has to be written on the shift side as the domain -- which means it must be
n |-> (m+n)/N (from n-sets to k-sets after a symmetry rewrite), not k |-> k*N - m.
The attempt written as k |-> k*N - m had the sets the wrong way round, and the
`obtain` failures follow from trying to destructure a hypothesis about the wrong set:
the membership being unpacked was the range membership of the k's, while the function
was being applied to an n.

So the next attempt should either rewrite with `← card_minus_family` on the other side,
or state the bijection as n |-> (m+n)/N with domain {n <= X : (m+n) % N = 0} and
codomain {k : m/N + 1 <= k}.

This is recorded as the last entry because it is the last blocker, and because the
diagnosis is now specific rather than 'it does not go through'.

## 1n. The last bijection: five attempts, and where it stands

card_filter_add_mod_zero is the last missing declaration of the e^{2s} count.  Five
attempts, all withdrawn.  The progression of diagnoses:

1. k |-> k*N - m written directly          -- stuck on casts and Nat.ModEq under subtraction
2. same, after card_filter_modEq_lt        -- dependent-elimination errors in `obtain`
3. same, with Finset.mem_filter.mp/.mpr    -- still dependent elimination
4. direction corrected to n |-> (m+n)/N    -- correct diagnosis, three small API mismatches
5. same, after fixing div_mul_cancel order -- two `omega` calls left, both on
                                              goals where the atoms are products like
                                              ((m+a)/N)*N, which is nonlinear in two
                                              variables and therefore out of omega's reach

So the statement and the proof strategy are right and the remaining obstacle is that
three steps need products of two variables, where omega does not apply.  The fix is
`nlinarith` with the appropriate `have`, or rewriting through `Nat.div_mul_cancel` before
the arithmetic, not another attempt at the same script.

Honest assessment: the e^{2s} Lean chain has 33 declarations -- the pair set, the fibre
decomposition, the three family counts, the shift-set identification, the disjointness,
and the filter bridge.  The one missing link is mechanical.  But even completed it
would give the exact finite sum, not the asymptotic, since the asymptotic needs real
analysis that is a separate project.

## 1o. A real defect in the split, found on the twelfth attempt

The partition used for the plus family -- `Ico 1 m` together with `Icc m X` -- is
**wrong at `m = 0`**: `Icc 0 X` contains `n = 0`, which is not in `Icc 1 X`.  So the
right-hand side is not a partition of the left-hand side, and no amount of tactic work
would have closed it.  Two of the three errors in the final attempt were exactly this:
a goal asking for `1 <= n` from `m <= n` and `n <= X` when nothing forces `m >= 1`.

The right cut is `Ico 1 m` together with `Icc (max 1 m) X`, with `m = 0` handled
separately -- a change to the statement, not to the tactic.

Recording this because it changes the diagnosis: eleven rounds were spent on tactic
shapes, and the twelfth found that the partition itself never held.  That is the most
useful thing that came out of the exercise, and it is exactly what the stress of
repeated failure eventually surfaced.

## 7.7 second identity: an executable protocol

Target (paper (7.7), second line), for `r > 0` and complex `s`, `w`:

  ∫_0^∞ u^(-1/2-s) (u+r)^(w-1) du = r^(w-1/2-s) B(1/2-s, 1/2+s-w).

Mathlib has **no** half-line Beta integral: `Complex.betaIntegral` is the (0,1) form and
`betaIntegral_scaled` the (0,a) form.  Grepping `Mathlib/Analysis/SpecialFunctions` and
`Mathlib/MeasureTheory/Integral` for cpow/rpow integrals over `Ioi 0` returns only the
Gamma and rpow-CFC material.  So the substitution has to be done by hand.  Three steps,
each with the lemma already identified:

### Step 1, affine scaling (u = r x)

  ∫_0^∞ u^(a-1) (u+r)^(w-1) du = r^(a+w-1) ∫_0^∞ x^(a-1) (1+x)^(w-1) dx.

Lemma: `MeasureTheory.integral_comp_mul_deriv_Ioi` (MeasureTheory/Integral/
IntegralEqImproper.lean:1115),

  ContinuousOn f (Ici a) → Tendsto f atTop atTop → (∀ x ∈ Ioi a, HasDerivWithinAt f (f' x)
  (Ioi x) x) → ContinuousOn g (f '' Ioi a) → IntegrableOn g (f '' Ici a) →
  IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici a) →
  ∫ x in Ioi a, (g ∘ f) x * f' x = ∫ u in Ioi (f a), g u

with f x = r x, f' = r, a = 0.  The only work is cpow: (r x)^(a-1) = r^(a-1) x^(a-1) and
(r x + r)^(w-1) = r^(w-1) (1+x)^(w-1), both for x > 0 and r > 0.

### Step 2, Moebius substitution (x = t/(1-t))

Lemma: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` — verified this round to
be stated for `F` any normed space over ℝ, so it applies to **complex-valued** integrands:

  MeasurableSet s → (∀ x ∈ s, HasDerivWithinAt f (f' x) s x) → InjOn f s →
  ∫ x in f '' s, g x = ∫ x in s, |f' x| • g (f x)

with f t = t/(1-t), f' t = 1/(1-t)^2, s = Ioi 0, f '' Ioi 0 = Ioi 0 hmm -- careful:
f maps (0,1) onto (0,∞), so s = Ioi 0 must be replaced by s = Ioi 0 ∩ Iio 1, or the map
t |-> t/(1+t) used instead, which sends (0,∞) onto (0,1) and avoids the pole.  The second
is cleaner and is the one to use.

Derivative of the cpow itself: `hasDerivAt_ofReal_cpow_const`,

  x ≠ 0 → r ≠ 0 → HasDerivAt (fun y => (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x.

### Step 3, match `Complex.betaIntegral`

After Steps 1-2 the integral is ∫_0^1 t^(a-1) (1-t)^(b-1) dt with a = 1/2-S and
b = 1/2+S-W, which is `Complex.betaIntegral (1/2 - S) (1/2 + S - W)` by definition.

Honest estimate: four to six rounds of cpow bookkeeping, no conceptual gap.  Recorded here
so the next attempt starts from the lemmas rather than from a search.

## (7.8) Fubini step: the exact obstruction

`tildeC0 Φ w = ∫_{y>0} (∫_{u>0} Φ u Φ(u+y)) y^(w-1) dy`, and the first step of (7.8) is
to swap the two integrations. Two approaches fail, and the reasons are worth recording:

1. `MeasureTheory.integral_integral_swap` needs `Integrable (uncurry f) (μ.prod ν)`.  With
   set integrals the measure is `(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))`,
   so the integrability input has to be stated for the *restricted* product, not for
   `volume.prod volume`.  Stated over `volume.prod volume` the rewrite does not fire.

2. Replacing the half-line integrals by full-line ones does **not** work, and the reason is
   specific: the factor `y^(w-1)` is not zero for `y < 0`.  Mathlib's `Complex.cpow` is
   `exp(z * log x)` with the principal branch, and `Complex.log` is defined on
   `{0}ᶜ` -- which includes the negative reals, where it returns `log|x| + iπ`.  So the
   integrand does not vanish off `y > 0` and the support of `Φ` cannot be used to drop the
   restriction.  (This is different from (7.10), where the integrand had no `y^(w-1)` and
   the restriction was free.)

So the swap has to be done with `IntegrableOn (uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0)` and
whatever lemma converts a set integral over a product set into an iterated one.  That is
the next thing to look for; the definitions `C0c`, `tildePhi`, `tildeC0`, `contour` are in
place and build.

## (7.8): the remaining derivation, written out

State after rounds 14-19 (all committed and green): definitions `C0c`, `tildePhi`,
`tildeC0`, `contour` (normalisation corrected: `(1/2π) ∫ f dt`, not `(1/2πi)`),
`tildeC0_eq_prod`, `tildeC0_iter`, `beta_halfline_shift`, `contour_mellin_inv`.

So we have

  tildeC0 Φ w = ∫_{y>0} (∫_{r>y} Φ (r-y) Φ r dr) y^(w-1) dy.

What remains splits into three steps, in order of difficulty.

### Step A: the triangular swap

  ∫_{y>0} ∫_{r>y} f(y,r) dr dy  =  ∫_{r>0} ∫_{0<y<r} f(y,r) dy dr.

This is the same obstruction as the (7.10) triangle, which was avoided there by noting
that both kernels were full-line convolutions.  Here that escape is not available: the
factor `y^(w-1)` does not vanish off `y > 0` (round 14), so the indicator cannot be
dropped.  The realistic route is `setIntegral_prod` on the set `{0 < y < r}` after
rewriting it as the image of the quadrant under the shear `(y,u) |-> (y, u+y)`, i.e. the
shear problem that `tildeC0_iter` avoided by keeping y outermost -- it cannot be avoided
once the order is exchanged.

### Step B: insert both Mellin inversions

  Φ(r-y) = contour_σ (s |-> (r-y)^(-s) (mellin Φ) s)     needs r > y
  Φ r     = contour_τ (t |-> r^(-t) (mellin Φ) t)

using `contour_mellin_inv` with `x = r-y` and `x = r`.  Then interchange the two contour
integrals with the real ones; absolute convergence on the contour is what licenses it, and
that is exactly what Lemma 3.4's bound (3.9) is for.  So Step B is not independent of
Lemma 3.4.

### Step C: evaluate the inner real integral

After Step B the inner integral is

  ∫_{0<y<r} (r-y)^(-s) y^(w-1) dy = r^(w-s) B(w, 1-s),

which is a Beta integral of exactly the shape `beta_halfline_shift` handles (with the
substitution y = r z), and the u^(A+B+1) prefactor is r^(w-s).  Combined with the second
factor r^(-t) this produces the kernel, and summing gives (7.8) with `K_-(s,w-s)` after
the `c = 2 form of the Beta` bookkeeping.

### Assessment

Step C is within reach (one more scaling lemma on top of `beta_halfline_shift`).
Step A is a known hard point of the same type as the (7.10) triangle.
Step B depends on Lemma 3.4, which is itself unformalised.  So (7.8) cannot be closed
before Lemma 3.4 is, and pretending otherwise would be dishonest.

## Honest state at round 20

Objective item by item:

  Thm 7.1 interval arithmetic        done
  Thm 5.1 Courant-Fischer            done
  Prop 3.5 e^s and e^{2s}            done, all three levels
  grh-compact                        compiled and axiom-audited
  Lemma 7.2 (7.4)(7.11)(7.10)(7.7)   done (37 theorems in Beta5.lean)
  Lemma 7.2 (7.8)                    measure theory done, analysis blocked on Step A/B
  Lemma 7.2 (7.9)(7.12)              not started, depend on Step B
  Lemma 3.4                          not started, would unblock Step B
  Prop 7.4                           not started, needs strip Hardy space
  Hexagon Thm 6.1                    not started, needs operator/arithmetic identification
  paper's GRH reference              done (new section in both PDFs)
  (S) attackable statement           done (IsS_iff_le_tMax, docs/S-HYPOTHESIS.md)
  unconditionalisation               equivalent to proving Goldbach

## Lemma 3.4: what it actually says, and what `gchi` already is

Reading the paper against the repository turned up a point worth fixing, because I had it
wrong when I wrote the round-21 roadmap.

The paper's section 2 defines `g_chi(s) = (L'/L)(1/2 + s, chi)`.  Lemma 3.4's display (3.8)
is then *an identity*, not a definition:

  (L'/L)(1/2+s, chi)
    = Z_chi(s) + (2, chi)
      - (1/2) [ (Gamma'/Gamma)(3/4 + s/2) - (Gamma'/Gamma)(3/2) ]
      + e_chi(1/2+s) - e_chi(2),

with Z_chi the zero sum (3.6) and e_chi the prime sum (3.7).  So g_chi is one object and
(3.8) is a theorem about it; my earlier phrasing, that the paper's g_chi is the right-hand
side, was wrong.

What this changes in practice: nothing needs to be redefined.  `Operator.lean` already has

  gchi N chi s = logDeriv (fun u => LFunction chi u) (1/2 + s),

which is exactly the paper's g_chi.  What is missing is Lemma 3.4 itself: the identity
(3.8), the growth bound (3.9), and the local uniform convergence of (3.6).  `GRHAvailable`
supplies the zero-location facts those need (`LFunction_eq_zero_re` and the primitive
variant), so the inputs are there; the missing machinery is the enumeration of the zeros by
imaginary part and the resulting zero-count, plus Mathlib's `Complex.digamma`
(`digamma_def : digamma = logDeriv Gamma`) for the Gamma terms and the generic `logDeriv`
for L'/L -- the last two do exist.

Also noted while reading: `ENConcrete.lean` and `ENHol.lean` take holomorphy of g_chi as a
hypothesis `hP`, with a comment that GRH(N) supplies it.  That hypothesis is precisely what
Lemma 3.4 would discharge, so those two files are the place to plug it in once it exists.

## Determination (round 26): Lemma 3.4 is not formalisable in this environment

Verified by grep rather than assumed, because the whole remaining chain hangs on it.

Lemma 3.4 needs three things.  Two exist:

  - the zero *location* facts, supplied by GRHAvailable (`LFunction_eq_zero_re`,
    `LFunction_eq_zero_re_of_isPrimitive`),
  - Gamma'/Gamma, which is Mathlib's `Complex.digamma` (`digamma_def : digamma =
    logDeriv Gamma`), and L'/L, which is the generic `logDeriv`.

The third does not exist.  (3.9) states

  g_chi(σ + it)  <<  log^2 N (|t| + 2),

and its proof needs a zero count, #{gamma : |gamma| <= T} << log N * T log T.  Searching
Mathlib:

  grep -rn 'preimage_zero_discrete|zero_discrete|zeros_discrete'  -> nothing
  grep -rn 'riemannZeta.*zero|zeroCount|card_zero' NumberTheory/ -> nothing (only
    pointwise facts like riemannZeta_one_ne_zero)

So there is no zero-counting, and not even a discrete-zero-set lemma, for either zeta or a
Dirichlet L-function.  Building it is a separate project of its own -- it needs the argument
principle or the Hadamard product, neither of which is in Mathlib either.

Consequences, each following from the one above:

  (7.8) step B   needs (3.9)            -> blocked
  (7.9)          needs (7.8)            -> blocked
  (7.12)         needs (7.8) and (7.9)  -> blocked
  Prop 7.4       needs strip Hardy space, also absent from Mathlib -> blocked
  Hexagon 6.1    needs the operator/arithmetic identification, not attempted -> open

This is the honestly stated end of what can be done here.  Everything that could be proved
without that infrastructure has been proved and audited; the rest needs a foundation that
does not exist yet.

## Correction (round 27): (7.8) step B does not need Lemma 3.4

The round-20 dependency analysis was wrong, and the error mattered: I had said step B of
(7.8) -- interchanging the contour integral with the two real integrals -- needs the
convergence bound (3.9) of Lemma 3.4, and therefore that (7.8) could not close before
Lemma 3.4 did.

That is false.  Look at what (7.8) actually integrates:

  Htilde_0(w) = (1/2πi) ∫_(eta) PhiTilde(s) PhiTilde(w-s) K_-(s, w-s) ds.

The three factors are PhiTilde (the Mellin transform of the weight Phi), another copy of
it, and K_- (the signed sum of Beta functions).  No g_chi appears anywhere.  So absolute
convergence of this integral is a statement about the decay of PhiTilde along vertical
lines -- which is a Fourier-decay statement about Phi -- and about the decay of K_-, and
not about the L-function at all.

Lemma 3.4 is still needed by the paper, and it is still in the objective; but it is needed
for the operator T_N and its norm, not for Lemma 7.2.  The two are independent.

### What step B actually needs, and how to get it

Decay of `mellin Φ` on vertical lines, i.e. (7.9)'s analytic content.  Since Φ is a smooth
compactly supported weight, the route is Mellin integration by parts:

  ∫_0^inf t^(s-1) Φ(t) dt = -(1/s) ∫_0^inf t^s Φ'(t) dt,

i.e. `mellin Φ s = -(1/s) mellin Φ' (s+1)`, and iterating k times gives
`mellin Φ (σ+it) = O(|s|^{-k})` provided Φ is C^k with the right support.

The tool is `MeasureTheory.integral_mul_deriv_eq_deriv_mul` (probed and available):

  ∫ u * v' = b' - a' - ∫ u' * v,

with u x = x^s, v = Φ, and both boundary terms zero because Φ is compactly supported.
Mathlib has no Mellin integration by parts (`mellin_hasDerivAt_of_isBigO_rpow` is
differentiation in s, not in t), so this has to be built.

So the next concrete target is `mellin_deriv_eq`, then its k-fold iteration, then the
`(1+|t|)^{-k}` bound.  That unblocks (7.8) step B and is also what (7.9) asks for.

## Mellin IBP: the integrability step, and the exact obstruction

Context: `mellin Φ s = -(1/s) mellin Φ' (s+1)` is to come from
`MeasureTheory.integral_mul_deriv_eq_deriv_mul` with u x = x^s, v = Φ.  Its six hypotheses
are: u differentiable on tsupport v, v differentiable on tsupport u, the two integrability
conditions, and the two endpoint limits.  Two of those are now proved
(`hasDerivAt_cpow_of_mem_tsupport`, `tsupport_subset_window`), and two turn out to have a
specific obstruction:

**`x |-> (x : C)^s` is not globally continuous.**  It is continuous on `(0, inf)` but not at
or below 0, because `Complex.cpow` is defined through the principal logarithm.  So
`Continuous.integrable_of_hasCompactSupport` cannot be applied to `x^s * deriv Φ` directly,
even though the product is supported inside `[1/3, 2/3]` where everything is fine.

This is the same phenomenon as round 14 (where `y^(w-1)` failed to vanish off `y > 0`): the
principal-branch cpow is not the real power, and each place it is used needs the restriction
carried explicitly rather than assumed away.

Two workable routes for the next attempt, neither tried yet:

1. prove the integrability from `IntegrableOn` on the bounded window plus the fact that the
   integrand vanishes outside it (`IntegrableOn.integrable` style, with the vanishing given
   by `eq_zero_of_not_mem_window` for Φ and by `deriv_eq_zero` off the window for Φ'),
2. replace the integrand by its restriction to the window, i.e. define the truncated
   function `if x ∈ Ioo (1/3) (2/3) then x^s * deriv Φ x else 0`, which is continuous because
   Φ' vanishes on the boundary and outside, and prove the two integrals equal.

Route 1 is shorter; route 2 is more robust because it gives global continuity outright.
Also worth noting: the second integrability lemma timed out at `isDefEq` (200k heartbeats),
so whatever form these take should avoid long definitional-unfolding chains at the
`continuous_ofReal_cpow_const` application.

## Mellin IBP assembly: the endpoint point, and the a.e. fix

State: IntervalIBP.lean has the four proved pieces (continuousOn_cpow_window,
interval_ibp_cpow, integral_Ioi_eq_interval, deriv_eq_zero_off_window, plus
window_endpoint_eq_zero in Beta5).  The assembly `mellin_deriv_eq` does not go through, and
round 36 recorded that it was attempted, failed, and reverted -- including the fact that I
wrongly announced it as passing mid-round because a `lake env lean | grep error` check
reported nothing while `lake build` later did.  Single-file `lake env lean` is not a
sufficient check; use `lake build <Module>`.

### The real remaining obstruction, precisely

`integral_Ioi_eq_interval` needs `F` to vanish on `(0, a] *including the endpoint a*`,
because its split uses `Ioc 0 a`.  For F = Φ that is fine.  For F = Φ' it is false: the
derivative of Φ at the boundary of its support window is unconstrained.

Relaxing to `(0, a)` is not enough by itself, because the endpoint a also appears in the
pointwise step: `a ∈ Ioc 0 a`, and `a ∉ Ioc a b`, so a falls in the branch where the
hypothesis is needed.

**The fix is to use a.e. equality instead of pointwise equality.**  Outside `Ioc a b`,
`F = 0` holds for every point except possibly `a` itself (for F = Φ') and `b` itself, and
those are two points, i.e. a null set.  So

  F =ᵐ[volume] (Ioc a b).indicator F,

and `MeasureTheory.setIntegral_congr_ae` gives the collapse of the half-line integral onto
the interval without ever needing the endpoint values.  That is the route to take: it
sidesteps precisely the point that has cost rounds 34-36.

### If that still fails

The fallback is to state (7.9) in conditional form -- `mellin_deriv_eq → decay` -- and leave
the assembly in BLOCKERS.md.  All the mathematics is proved; what remains is hypothesis
bookkeeping around one null set.  That should not be allowed to consume more rounds than the
mathematics did.

## (7.8) step 1: the K_- bound, blocked by a Lean elaboration stall (round 53-54)

The mathematics is settled and short: for `Re s, Re t > 0`,

  ‖Beta s t‖ ≤ ∫_0^1 x^(Re s - 1) (1-x)^(Re t - 1) dx,

and on a vertical contour `Re z = eta` the right-hand side is a fixed number, so `K_-` is
bounded there -- no Gamma asymptotics needed, which matters because Mathlib has none.

What blocks it is Lean, not mathematics.  Every attempt stops with

  typeclass instance problem is stuck: NormedSpace ℝ ?m

at the application of `intervalIntegral.norm_integral_le_integral_norm`, whose signature is

  {a b : ℝ} {f : ℝ → E} {μ : Measure ℝ} : a ≤ b → ‖∫ x in a..b, f x ∂μ‖ ≤ ∫ x in a..b, ‖f x‖ ∂μ.

Six attempts, each failing at the same line:

  1. plain application, integrand written with `((1 - x : ℝ) : ℂ)` -- wrong cast shape anyway
  2. explicit `f :=`, correct integrand shape `(1 - (x : ℂ))` -- still stuck
  3. added `(E := ℂ)` -- still stuck
  4. stated the whole inequality explicitly, then `apply` -- still stuck
  5. `intervalIntegral.norm_integral_le_of_norm_le` variant -- needs IntervalIntegrable g
  6. same as 4 after pinning every implicit -- still stuck

The likely cause is that `f` is a **lambda whose codomain type is itself a metavariable**
until the cpow elaboration finishes, so `E` never gets determined before the instance search
runs.  A fix that has not been tried: define the integrand as a **named function** with an
explicit type first.

    noncomputable def betaKernel (s t : ℂ) (x : ℝ) : ℂ :=
      (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (t - 1)

and then apply the lemma to `betaKernel s t`, whose type is `ℝ → ℂ` by construction.  That
should remove the ambiguity at its source rather than working around it at each call site.

### (goal round 1) The fix that works for the stall

A **named** integrand defeats the `NormedSpace ℝ ?m` stall:

```lean
noncomputable def betaKernel (s t : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (t - 1)
```

applying `intervalIntegral.norm_integral_le_integral_norm (f := betaKernel s t)` now works --
`E = ℂ` is fixed by construction.  Remaining, all routine:

1. `volume ({0,1} : Set ℝ) = 0` -- `simp` after `MeasureTheory.ae_iff` leaves
   `¬x = 0 → x = 1 ↔ x = 0 ∨ x = 1`, which `tauto` should close.
2. In `uIoc 0 1` the lower bound is already strict (`0 < x`), so use `hxc.1` directly.
3. `Complex.norm_cpow_eq_rpow_re_of_pos` needs `((1 - x : ℝ) : ℂ)`, not `1 - (x : ℂ)`;
   insert `have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring`.

## (goal round 39) (7.8) step 4 is blocked by the ABSENCE OF MELLIN INVERSION

Steps 1-3 of the (7.8) plan are now formalised (rounds 22-38):

* K_- bounded on vertical lines          -- BetaBound2.norm_Kminus_bdd
* contour integrand integrable           -- ContourAssembly.contour_integrand_integrable
* joint integrability on R x (0,inf)     -- MellinJoint5.contour_integrand_joint_integrable
* both contour x halfline exchanges      -- MellinJoint6.contour_exchange_x,
                                           MellinJoint8.contour_exchange_y

Step 4 cannot be done as stated.  The reason is not a Lean difficulty: the identity

  (7.8)  Htilde_0(w) = (1/2pi i) INT_(eta) PhiTilde(s) PhiTilde(w-s) K_-(s, w-s) ds

is DERIVED in Li--Liu from the double convolution integrals (7.4) for C0 and J0 by applying
Mellin inversion to PhiTilde inside the convolution transforms (their proof text: 'Insert
Mellin inversion for phi(u) = u^(-1/2) Phi(u) into the convolution transforms').  Without
inversion there is no way to get from the real-variable convolutions C0, J0 to an expression
involving PhiTilde on a vertical line: the two sides live in different variables.

Evidence that Mathlib cannot supply it:

  $ grep -rln 'Mellin' lean/.lake/packages/mathlib/Mathlib   -->  no output at all

Mathlib has no Mellin transform, hence no Mellin inversion.  The `mellin` used throughout
this development is defined locally (paper/src/Mellin*.lean).  So the situation is the same
shape as the earlier blockers (Lemma 3.4 needs zero counting, Prop 7.4 needs strip Hardy
spaces): a standard analytic ingredient that Mathlib simply does not have yet.

What a formalisation of Mellin inversion would take (assessment, not a claim):

1. reduce to Fourier inversion by the change of variable u = e^x: for phi compactly supported
   in (0, inf) and smooth, the Mellin inversion formula on a vertical line becomes Fourier
   inversion of a compactly supported smooth function, which Mathlib DOES have
   (Schwartz/Fourier inversion machinery in Mathlib.Analysis.Fourier);
2. handle the half-density u^(-1/2) and the passage from the strip 0 < Re s < 1 to the
   specific lines Re s = sigma used in the model integral;
3. bookkeeping for the two variables s and w-s (the second Mellin factor is evaluated at
   w-s, so the inversion must be applied with a shift).

That is a self-contained project of its own size, roughly comparable to the contour machine
built in rounds 22-38 but with a different flavour (real analysis / Fourier rather than
complex contour estimates).  It is NOT a matter of 'finishing' (7.8) with the Beta identities
of Beta5.lean: those identities (7.7) are exactly what converts the halfline integrals of the
KERNEL into Beta functions, i.e. they are used on the contour side AFTER inversion has put
PhiTilde there -- they are not a substitute for inversion.

Consequence for the goal: the (7.8) objective as stated (formalise the identity) cannot be
closed without first formalising Mellin inversion.  The four-step plan's steps 1-3 are done;
step 4 splits into 4a (Mellin inversion, new sub-project) and 4b (the Beta-sum bookkeeping,
which is short once 4a exists).  This entry records the split rather than pretending 4 is
nearly finished.
## CORRECTION to the entry above: MELLIN INVERSION IS IN MATHLIB -- the blocker was false

The entry above claims Mathlib has no Mellin transform and therefore no Mellin inversion, and
cites `grep -rln 'Mellin' lean/.lake/packages/mathlib/Mathlib` returning nothing.  That grep
proved nothing: **the path does not exist**.  `lean/.lake/packages` is absent; Mathlib lives at

  lean/grh-lean/grh/.lake/packages/mathlib

as the lakefile says (`path = "../grh-lean/grh/.lake/packages/mathlib"`).  Grepping there:

  Mathlib/Analysis/MellinTransform.lean   -- def mellin, def mellinInv, MellinConvergent,
                                             VerticalIntegrable, mellin_cpow_smul, ...
  Mathlib/Analysis/MellinInversion.lean   -- mellin_eq_fourier, mellinInv_eq_fourierInv,
                                             and the inversion theorem

    theorem mellinInv_mellin_eq (sigma : R) (f : R -> E) {x : R} (hx : 0 < x)
        (hf : MellinConvergent f sigma) (hFf : VerticalIntegrable (mellin f) sigma)
        (hfx : ContinuousAt f x) : mellinInv sigma (mellin f) x = f x

So (7.8) step 4a (the inversion step) is NOT a missing-Mathlib blocker: the required theorem
exists, together with the Fourier-inversion proof of it.  The (7.8) derivation can proceed.

Lesson, and it is the second time this pattern has bitten this project (cf. the audit-name
entry): **absence of a grep hit is only evidence if the path exists**.  `grep` on a missing
directory prints an error that a `2>/dev/null` swallows, and an empty result then reads as
absence.  Before recording 'Mathlib does not have X', run `ls` on the directory first (or grep
without suppressing stderr).  A blocker entry that says 'a standard ingredient is missing from
Mathlib' must quote the exact path it searched and the `ls` proving the path exists.

---

# API blockers met while formalising (7.8) (rounds 41–90, 2026-11-30)

Each entry is a place where Lean stopped us, with the exact symptom and the workaround that
ended up in the code.  Written so the (7.9)/(7.12) work does not rediscover them.

## `Kminus` is a `noncomputable def`, so `rw [Kminus]` fails

**Symptom.** `rw [Kminus]` reports `Failed to rewrite using equation theorems for 'Kminus'`.
`simp only [Kminus]` works (and then `ring_nf` can normalize the Beta arguments
`1/2 - (w - s)`, `1/2 + s - w`, `s + (w - s)` inside the Beta atoms).

## `Measurable.prod` goes the wrong way in this Mathlib

**Signature.** `Measurable.prod : (Measurable fun a => (f a).1) -> (Measurable fun a => (f a).2)
-> Measurable f` -- it proves measurability of a pairing from its projections, not the converse.
Same for `Measurable.prod_mk` / `measurable_prod_mk`, which do not exist.

**Workaround.** Never build pairings; expand the function pointwise.  For `x ^ z` use
`Complex.cpow_def : x ^ z = if x = 0 then (if z = 0 then 1 else 0) else exp (log x * z)`
and prove the three branches measurable while keeping the arguments separate.  The reusable
lemma is `measurable_cpow_comp : Measurable f -> Measurable g -> Measurable (fun a => f a ^ g a)`.

## No measurability/differentiability lemma for `Complex.betaIntegral`

**Symptom.** `Complex.measurable_betaIntegral`, `Complex.differentiable_betaIntegral`,
`Complex.continuous_betaIntegral` do not exist (in this Mathlib), so `t |-> B(u t, v t)` has no
direct measurability proof.

**Workaround** (`measurable_beta_vertical`, `measurable_beta_both`).  Use the definition
`Complex.betaIntegral u v = ∫ x in 0..1, (x:ℂ)^(u-1) * (1-x)^(v-1)` and the parameter-integral
route: `intervalIntegral.integral_of_le` turns it into an integral over
`volume.restrict (Ioc 0 1)`, joint measurability of the uncurry of
`(t,x) |-> x^(u t - 1) (1-x)^(v t - 1)` gives `StronglyMeasurable (uncurry ...)` via
`Measurable.stronglyMeasurable`, and `StronglyMeasurable.integral_prod_right` gives the
measurability of the parametrised integral.  `measurable_beta_both` is stated for an arbitrary
measurable space so that it also applies to kernels on ℝ × ℝ.

## `Measure.prod_restrict` needs one factor rewritten to `restrict univ`

**Symptom.** The target `(volume.restrict (Ioi 0)).prod volume` does not match
`Measure.prod_restrict`, whose statement is
`(μ.restrict s).prod (ν.restrict t) = (μ.prod ν).restrict (s ×ˢ t)`.

**Workaround.** First `conv_lhs => rw [← Measure.restrict_univ (μ := volume)]`, then
`rw [Measure.prod_restrict]; simp`, giving
`(volume.restrict (Ioi 0)).prod volume = (volume.prod volume).restrict (Ioi 0 ×ˢ univ)`.

## `self_mem_ae_restrict` is the raw measure statement; use `ae_restrict_iff'`

**Symptom.** `self_mem_ae_restrict h` has type `(μ.restrict s) sᶜ = 0`, not the filter
statement `∀ᵐ x ∂(μ.restrict s), x ∈ s`; `.mono` on it fails with `Invalid field 'mono'`.

**Workaround.** To prove a.e. facts on a restricted measure use
`rw [MeasureTheory.ae_restrict_iff' hs]` and then `filter_upwards`; singleton-null facts are
proved with `rw [MeasureTheory.ae_iff]; simp`, followed by `.mono`.

## `integrableOn_Ioi_rpow_of_lt` lives in the root namespace

**Symptom.** Both `MeasureTheory.integrableOn_Ioi_rpow_of_lt` and
`Real.integrableOn_Ioi_rpow_of_lt` are unknown constants, and so is
`intervalIntegral.integrableOn_Ioi_rpow_of_lt`.

**Reason.** `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean` opens
`Real Set Filter MeasureTheory intervalIntegral` and declares no namespace, so the name is at
the root.  With `open MeasureTheory` in the file, the bare name works.

## Eight-hypothesis assembly: 8M heartbeats, and `?_` beats explicit arguments

**Symptom.** In `MellinPow31`, elaborating the final assembly (seven large integrability
hypotheses plus the model-hypothesis block) times out at `whnf`/`isDefEq` with the default
budget (200 000).  Empirically: 800k and 4M still time out; 8M succeeds; and passing the
arguments *explicitly* to `Htilde0_eq_contourRHS_full` is only worse (4M timed out), so
`refine ... ?_ ...` with the proofs as separate bullets is the cheaper form.

**Mitigation in the code.** (a) the seven large hypotheses are bundled in
`structure SectionData` (MellinPow31) so the theorem statement is short; (b) only this single
module keeps `set_option maxHeartbeats 8000000`, and `MellinPow32`–`35` were verified to build
at the default budget (`lake build MellinPow35` ≈ 1m40s); (c) the user-facing API
(`MellinBundle`) builds in ~30s at the default budget.  If more speed is needed, bundle the
intermediate `MellinPow20`–`31` theorems the same way.

## Small but repeated: rewriting after a factor becomes zero

- After `rw [h]` with `h : φ (...) = 0`, the term is `0 * ...`; the next simplification must be
  `zero_mul`, not `mul_zero`.  Conversely a leading `... * 0` needs `mul_zero` first.
- A `rw` can close a `0 ≤ 0` goal, after which a following `norm_num` reports
  `No goals to be solved` -- delete the redundant tactic.
- `rw [MeasureTheory.Measure.real]` unfolds *all* `Measure.real` occurrences, so a second
  `rw` of the same lemma fails with `Failed to rewrite using equation theorems`.

## Real-part arithmetic with `w.re = 2σ`

**Symptom.** Goals like `(1/2 + (σ + t*I) - w).re - 1 = (1/2 - σ) - 1` do not close by
`ring`/`linarith`: `(1/2 : ℂ).re` is not simplified, and rewriting with
`hσw : 2 * σ = w.re` fails because the needed direction is `w.re = 2 * σ`.

**Recipe.** Provide `hhalf : ((1/2 : ℂ)).re = 1/2` and `hw2 : w.re = 2 * σ := hσw.symm`,
put both into the `simp only [...]` list, then `ring`.

## `ContinuousOn.rpow_const` and the opaque `((fun x => u) + id) x`

**Symptom.** `Or.inl (by positivity)` fails for `u + x ≠ 0`; with `intro hzero; linarith` the
hypothesis appears as `((fun x => u) + id) x = 0`, which `linarith` cannot use.

**Workaround.** `intro hzero; simp only [Pi.add_apply, id_eq] at hzero; linarith`.

# Resolutions and API notes from the 2026-11-30 pass (written for the (7.9) / (7.5) / (7.12) work)

## §1h is resolved: `P_N` is holomorphic on `Re w > 0`

The entry above says the obstruction "is not a missing lemma" and that the product converges only
conditionally on `Re w > 0`.  Both halves are wrong; see `VERIFICATION.md`, addendum of 2026-11-30.

- The product converges *absolutely* on `Re w > 0`: `|z_p| = p^(-σ)/(p-2) ≤ 3 p^(-(1+σ))`.
- The obstruction was two lossy bounds.  `summable_PNprod_term` now uses `p/(p-2) ≤ 3`; and for the
  logarithm, `Complex.norm_log_one_add_le` (which only needs `‖z‖ < 1`) handles the one prime, `p = 3`,
  where `norm_log_one_add_half_le_self` fails.  Its single term is absorbed into a majorant through a
  constant times the summable weight `p^(-(2+σ))`, so no splitting of the product is needed.
- `PNprod_differentiableAt`, `KN212_differentiableAt` and `EN_differentiableAt_KN212` no longer carry any
  hypothesis beyond the paper's strip.

## §2 is resolved: product monotonicity over `ℝ`

`Finset.prod_le_prod` in this Mathlib revision takes an instance argument `[MulLeftMono N]`, and no such
instance is found for `ℝ` (the synthesis fails before the pointwise argument is considered, so naming the
arguments does not help).  `MellinDecaySix.prod_le_prod_real` proves monotonicity for nonnegative factors by
`Finset.induction` and `mul_le_mul`; use it instead.

## The `k`-fold Mellin integration by parts (rounds 46-47) is resolved

`MellinIterate.mellin_iterate_ibp`.  The six failed attempts induced at a fixed `Φ`, so the induction
hypothesis could not be instantiated at `deriv Φ`.  The fix is to prove
`have main : ∀ k Φ, (hypotheses of order k) → …` and induce on `k` there; then the step applies the
hypothesis at `deriv Φ` through `(deriv^[n]) (deriv Φ) = (deriv^[n+1]) Φ` (`Function.iterate_succ`).

On top of it, `MellinDecaySix.norm_mellin_decay_six` is (7.1): `‖PhiTilde(σ+it)‖ ≤ C (1+|t|)⁻⁶`, uniformly
on compact intervals of `σ`.  The support hypothesis has to range over `n ≤ 6`, not `n < 6`: the sixth
derivative is what the remaining transform integrates.

## (7.9): what is actually needed, and why (7.1) does not give it

(7.12) uses (7.9) on `I = [2σ, 3/2]`.  Through (7.8) one only reaches the single line `Re w = 2σ`, since
(7.8) is proved under `2σ = Re w`.  So (7.9) has to come from integration by parts on `H₀` itself, on every
vertical line `Re w > 0`.  Two obstacles, both about the boundary at `0`:

- `mellin_deriv_eq` is tied to the window `[1/3, 2/3]` (`mellin_eq_interval_ae`), and `H₀` does not vanish
  near `0` (`H₀(y) → 2 c_φ` as `y → 0⁺`).
- `MeasureTheory.integral_mul_deriv_eq_deriv_mul` needs `u` differentiable on `tsupport v`, and
  `u = x ↦ (x : ℂ)^s` is not differentiable at `0 ∈ tsupport H₀`.

The route that avoids both is to integrate by parts in the Fourier variable: write `mellin_eq_fourier` as
`H̃₀(σ+it) = ∫_ℝ H₀(e^x) e^{σx} e^{itx} dx` (up to the normalisation of that lemma), and integrate by parts
in `x` with `u = exp (-i t x)`, which is differentiable everywhere.  This needs `H₀ ∈ C⁶` with integrable
derivatives of `x ↦ H₀(e^x) e^{σx}`.  For the regularity: `C₀(y) = ∫ φ(u) φ(u+y) du` and (after extending
the integral over `(0, y)` to the whole line, which costs nothing because `φ` is supported in `[1/3, 2/3]`)
`J₀(y) = ∫ φ(u) φ(y-u) du`; then `hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates under
the integral, at every order.

## API notes (each cost at least one failed attempt)

- `mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c` and
  `mul_le_mul_of_nonneg_right : b ≤ c → 0 ≤ a → b * a ≤ c * a`.  Passing the inequality of the *inner*
  factor to the lemma for the *outer* product fails with a message that looks like a name error.
- `inv_le_inv₀` takes two positivity arguments and returns an iff; for `1 / b ≤ 1 / a` use
  `one_div_le_one_div_of_le (ha : 0 < a) (h : a ≤ b)`.
- `simp only [norm_inv, inv_eq_one_div]` rewrites the inverse *inside* the norm first, so `norm_inv` never
  fires.  Use `rw [norm_inv]` and then `simp only [← one_div]`.  `norm_neg`, `norm_one`, `one_pow` are at
  the root, not in `Complex`.
- `Real.summable_nat_rpow : Summable (fun n => (n : ℝ) ^ p) ↔ p < -1`; `Complex.norm_log_one_add_le`
  (`Analysis/SpecialFunctions/Complex/LogBounds.lean`) bounds `‖log (1 + z)‖` for every `‖z‖ < 1`.
- `Real.rpow_lt_rpow_of_exponent_le (hx : 1 < x)`, `Real.rpow_le_rpow_of_exponent_le (hx : 1 ≤ x)`,
  `pow_le_pow_left₀`.  `Real.rpow_lt_rpow_self_iff` does not exist.
- `hasDerivAt_tsum_of_isPreconnected` takes, in order: `Summable u`, `IsOpen t`, `IsPreconnected t`,
  the termwise derivative, the bound `‖g' n y‖ ≤ u n`, `y₀ ∈ t`, `Summable fun n => g n y₀`, `y ∈ t`.
- `Function.iterate_two` does not exist.  After `interval_cases n`, the numerals in `deriv^[0 + 1]` are
  not in simp normal form; `exact` closes such goals by defeq, `simpa only [Function.iterate_one]` does not.
- `Set.mem_setOf_eq` is deprecated in favour of `Set.mem_ofPred_eq`.
- A cast numeral and a numeral are different atoms for `ring` and `rw`: `s + ↑2` versus `s + 2`.  Close
  with `congr 2 <;> push_cast <;> ring`, or define constants with the numeral rather than the cast.
- In `have h : T := by tac₁; tac₂` the semicolon binds to the innermost `by`; put the tactics on separate
  lines.
- Block comments nest.  A module docstring that mentions `/-!` opens a comment it never closes.
