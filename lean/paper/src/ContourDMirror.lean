/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourDBlock

/-!
# Layer 2 of the `D` block: the kernel as a Dirichlet series

`ContourDBlock` supplies the `D`-block functional `DquadForm` in the same
language as `Operator.TquadForm`, and identifies its conjugation-free core with
Lemma 7.2's `Ddiag`.  This file does the analytic half of the remaining
interface: it expands the kernel of `DquadForm` into its Dirichlet series and
interchanges sum and integral, so that the `D` block becomes an explicit series
in the contour functionals

    H_σ(n) = ∫_t n^{-(σ+it)} g_σ(t)/(1+σ+it) dt      (`HlineAt`),

    H(n)   = H_α(n) + H_β(n)                          (`HcontourAt`).

The paper's `Γ_N` pairs the data on the two lines with its complex conjugate
(`h` against `conj h`); that pairing is recorded as `MirrorContour`.

Nothing here is assumed: the interchange is
`MeasureTheory.integral_tsum_of_summable_integral_norm`, with the dominance
supplied by the quadratic decay of `g` and the convergence of
`∑_n Λ(n)² n^{-1-σ}` (`H0Seven12Diag.summable_DNmajorant`).

Note on the range of the lines: the bound below uses `n^{-σ} ≤ 1`, so the
statements require `0 ≤ σ`.  The paper's lines are `α, β > 0`, so this is no
loss.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ArithmeticFunction
open scoped Topology

attribute [local instance] Classical.propDecidable

namespace BandCollapse

/-! ## 1. The line functionals -/

/-- **The line functional** `H_σ(n) = ∫_t n^{-(σ+it)} g(t)/(1+σ+it) dt`, for data
`g` given as a function of the line parameter.  With `g t = h (σ+it)` this is
`ContourShiftMellin.HlineOf h σ n`. -/
noncomputable def HlineAt (g : ℝ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
    * g t / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)

/-- `HlineAt` is `HlineOf` for data read off a holomorphic function. -/
lemma HlineAt_eq_HlineOf (h : ℂ → ℂ) (σ : ℝ) (n : ℕ) :
    HlineAt (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) σ n = HlineOf h σ n := rfl

/-- **The two-line (contour) functional** `H(n) = H_α(n) + H_β(n)`. -/
noncomputable def HcontourAt (h : ContourFun) (α β : ℝ) (n : ℕ) : ℂ :=
  HlineAt h.1 α n + HlineAt h.2 β n

/-- **The paper's mirror pairing on `Γ_N`**: the second line carries the
complex conjugate of the first line's data. -/
def MirrorContour (h : ContourFun) : Prop := h.2 = fun t : ℝ => starRingEnd ℂ (h.1 t)

/-- **The class on which `hD` holds**: contour data whose contour functional is
real.  In the paper this is a theorem, not an assumption — `H(n) = 2π Φ(n/N)`
with `Φ` real, by Mellin inversion; here it is recorded as the defining property
of the class. -/
def RealContour (h : ContourFun) (α β : ℝ) : Prop :=
  ∀ n : ℕ, starRingEnd ℂ (HcontourAt h α β n) = HcontourAt h α β n

/-! ## 2. The `n`-th term of the `D` kernel on one line -/

/-- **The `n`-th term** of the `D`-kernel expansion against data `g` on the line
`σ + iℝ`, at the outer point `s`. -/
noncomputable def dLineTerm (N : ℕ) (σ : ℝ) (g : ℝ → ℂ) (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
    * ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
        * g t / (1 + (σ : ℂ) + (t : ℂ) * Complex.I))

/-- **Pointwise expansion** of the `D` kernel, in the two complex variables. -/
theorem Dkernel_mul_eq_tsum_gen {N : ℕ} (g : ℂ) {s z : ℂ}
    (hs1 : (1 : ℂ) + s ≠ 0) (hz1 : (1 : ℂ) + z ≠ 0) :
    Dkernel N s z * g
      = ∑' n : ℕ,
          -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * ((n : ℂ) ^ (-z) * g / (1 + z)) := by
  rw [Dkernel_eq_tsum, ← tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [diagCoeff]
  · have hn : (n : ℂ) ≠ 0 := by
      have : 0 < n := h
      exact_mod_cast this.ne'
    have key : (n : ℂ) ^ (-(1 + (s + z))) = (n : ℂ) ^ (-(1 + s)) * (n : ℂ) ^ (-z) := by
      rw [show -(1 + (s + z)) = -(1 + s) + (-z) by ring, Complex.cpow_add _ _ hn]
    rw [key]
    field_simp

/-- **Pointwise expansion** of the `D` kernel against one line. -/
theorem Dkernel_mul_eq_tsum {N : ℕ} {σ : ℝ} (hσ : -1 < σ) (g : ℝ → ℂ) {s : ℂ}
    (hs1 : (1 : ℂ) + s ≠ 0) (t : ℝ) :
    Dkernel N s (onLine σ t) * g t = ∑' n : ℕ, dLineTerm N σ g s n t := by
  have hz1 : (1 : ℂ) + onLine σ t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [onLine] at this
    linarith
  rw [Dkernel_mul_eq_tsum_gen (g t) hs1 hz1]
  refine tsum_congr (fun n => ?_)
  unfold dLineTerm
  simp only [onLine]
  ring

/-! ## 3. Norms, continuity and integrability of the terms -/

/-- `‖n^{-w}‖ = n^{-Re w}` for `n ≥ 1`. -/
lemma norm_cpow_neg_of_one_le {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    ‖(n : ℂ) ^ (-w)‖ = (n : ℝ) ^ (-w.re) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
  congr 1

/-- On a line with `σ ≥ 0`, the Hardy denominator has norm at least `1`. -/
lemma one_le_norm_one_add {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  have hre : ((1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I).re = 1 + σ := by simp
  have h1 : |1 + σ| ≤ ‖(1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)
    rwa [hre] at this
  have h2 : (1 : ℝ) ≤ |1 + σ| := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + σ)]
    linarith
  linarith

/-- **Pointwise bound.**  The `n`-th term is bounded by the Dirichlet majorant
`Λ(n)² n^{-1-Re s}` times the quadratic decay of the data, uniformly in `σ ≥ 0`. -/
lemma norm_dLineTerm_le {N : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) {C : ℝ} (hC : 0 ≤ C)
    {g : ℝ → ℂ} (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) (n : ℕ) (t : ℝ) :
    ‖dLineTerm N σ g s n t‖
      ≤ (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
          * ((1 + |t|) ^ 2)⁻¹ := by
  have hz1 : (1 : ℝ) ≤ ‖(1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I‖ :=
    one_le_norm_one_add hσ0 t
  have hdecay0 : ‖g t‖ ≤ C * ((1 + |t|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact hdecay t
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
    have hzero : dLineTerm N σ g s 0 t = 0 := by
      unfold dLineTerm
      rw [hcoe]
      simp
    rw [hzero, norm_zero, hcoe]
    simp
  · have hn1 : 1 ≤ n := h
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
    have hA : ‖-((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / ((1 : ℂ) + s))‖
        = diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) / ‖(1 : ℂ) + s‖ := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (diagCoeff_nonneg N n), norm_cpow_neg_of_one_le hn1 (1 + s),
        show (1 + s).re = 1 + s.re by simp]
    have hB : ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * g t
        / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖
        = (n : ℝ) ^ (-σ) * ‖g t‖ / ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      rw [norm_div, norm_mul, norm_cpow_neg_of_one_le hn1 ((σ : ℂ) + (t : ℂ) * Complex.I)]
      have hre : -(((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ := by simp
      rw [hre]
    have hzpos : (0 : ℝ) < ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by linarith
    have hns : (n : ℝ) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have hstep : (n : ℝ) ^ (-σ) * ‖g t‖
          / ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖
        ≤ C * ((1 + |t|) ^ 2)⁻¹ := by
      rw [div_le_iff₀ hzpos]
      calc (n : ℝ) ^ (-σ) * ‖g t‖ ≤ 1 * (C * ((1 + |t|) ^ 2)⁻¹) := by
            gcongr
        _ ≤ (C * ((1 + |t|) ^ 2)⁻¹) * ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
            nlinarith [hz1, mul_nonneg hC (by positivity : (0:ℝ) ≤ ((1 + |t|) ^ 2)⁻¹)]
    calc ‖dLineTerm N σ g s n t‖
        = (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) / ‖(1 : ℂ) + s‖)
          * ((n : ℝ) ^ (-σ) * ‖g t‖
              / ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖) := by
          unfold dLineTerm
          rw [norm_mul, hA, hB]
      _ ≤ (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) / ‖(1 : ℂ) + s‖)
          * (C * ((1 + |t|) ^ 2)⁻¹) := by
          gcongr
          exact div_nonneg (mul_nonneg (diagCoeff_nonneg N n)
            (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
      _ = (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
            * ((1 + |t|) ^ 2)⁻¹ := by
          field_simp

/-- Continuity of the `n`-th term in `t` (`n ≥ 1`; for `n = 0` the term vanishes). -/
lemma continuous_dLineTerm {N : ℕ} {σ : ℝ} (hσ : -1 < σ) {g : ℝ → ℂ}
    (hcont : Continuous g) {s : ℂ} (hs1 : (1 : ℂ) + s ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (dLineTerm N σ g s n) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this.ne'
  have hcoef : Continuous fun _ : ℝ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) := continuous_const
  have hcp : Continuous fun t : ℝ =>
      (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hinner : Continuous fun t : ℝ => -((σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact hinner.const_cpow (Or.inl hn0)
  have hden : Continuous fun t : ℝ => (1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I := by
    fun_prop
  have hne : ∀ t : ℝ, (1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact hcoef.mul ((hcp.mul hcont).div hden hne)

/-- The majorant of the `n`-th term is integrable. -/
lemma integrable_dLineMajorant (K : ℝ) :
    Integrable (fun t : ℝ => K * ((1 + |t|) ^ 2)⁻¹) :=
  integrable_inv_one_add_abs_sq.const_mul K

/-- Each term is integrable. -/
lemma integrable_dLineTerm {N : ℕ} {σ C : ℝ} (hσ : -1 < σ) (hσ0 : 0 ≤ σ) {g : ℝ → ℂ}
    (hcont : Continuous g) (hC : 0 ≤ C) (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) (n : ℕ) :
    Integrable (dLineTerm N σ g s n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hzero : dLineTerm N σ g s 0 = fun _ => 0 := by
      funext t
      unfold dLineTerm
      have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
      rw [hcoe]
      simp
    rw [hzero]
    exact integrable_zero _ _ _
  · refine Integrable.mono'
      (integrable_dLineMajorant
        ((C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))))
      (continuous_dLineTerm hσ hcont hs1 h).aestronglyMeasurable ?_
    filter_upwards with t
    exact norm_dLineTerm_le hσ0 hC hdecay hs hs1 n t

/-- **Summability of the integrated norms**, the dominance input of the
interchange.  Reduces to `∑_n Λ(n)² n^{-1-Re s} < ∞`. -/
lemma summable_integral_norm_dLineTerm {N : ℕ} {σ C : ℝ} (hσ0 : 0 ≤ σ)
    {g : ℝ → ℂ} (hC : 0 ≤ C) (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖dLineTerm N σ g s n t‖) := by
  have hbase : Summable (fun n : ℕ => diagCoeff N n * (n : ℝ) ^ (-(1 + s.re))) := by
    have := summable_DNmajorant (N := N) (σ := s.re) hs
    simpa [diagCoeff] using this
  have hmaj : Summable (fun n : ℕ =>
      (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
        * (∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹)) := by
    have := hbase.mul_left ((C / ‖(1 : ℂ) + s‖) * ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
    (fun n => ?_) hmaj
  calc ∫ t : ℝ, ‖dLineTerm N σ g s n t‖
      ≤ ∫ t : ℝ, (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
          * ((1 + |t|) ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg _))
          (integrable_dLineMajorant _) (Filter.Eventually.of_forall (fun t => ?_))
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          simp only []
          have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
          have hzero : dLineTerm N σ g s 0 t = 0 := by
            unfold dLineTerm
            rw [hcoe]
            simp
          rw [hzero, norm_zero, hcoe]
          simp
        · exact norm_dLineTerm_le hσ0 hC hdecay hs hs1 n t
    _ = (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
          * (∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹) := by
        rw [integral_const_mul]

/-- The integrated terms are themselves summable (needed to add the two lines). -/
lemma summable_integral_dLineTerm {N : ℕ} {σ C : ℝ} (hσ0 : 0 ≤ σ)
    {g : ℝ → ℂ} (hC : 0 ≤ C) (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    Summable (fun n : ℕ => ∫ t : ℝ, dLineTerm N σ g s n t) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => norm_integral_le_integral_norm _)
    (summable_integral_norm_dLineTerm hσ0 hC hdecay hs hs1)

/-! ## 4. The `D` action as a Dirichlet series -/

/-- **One line of the `D` action**, expanded into its Dirichlet series:

  `∫_t D_N(s,σ+it) g(t) dt = -∑_n Λ(n)²[n⊥N] n^{-(1+s)}/(1+s) · H_σ(n)`.

The interchange is `integral_tsum_of_summable_integral_norm`; the constant is
pulled out of each integral with `integral_const_mul`. -/
theorem Dapply_line_eq_tsum {N : ℕ} {σ C : ℝ} (hσ : -1 < σ) (hσ0 : 0 ≤ σ) {g : ℝ → ℂ}
    (hcont : Continuous g) (hC : 0 ≤ C) (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    (∫ t : ℝ, Dkernel N s (onLine σ t) * g t)
      = ∑' n : ℕ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * HlineAt g σ n := by
  have hfun : (fun t : ℝ => Dkernel N s (onLine σ t) * g t)
      = fun t : ℝ => ∑' n : ℕ, dLineTerm N σ g s n t :=
    funext (Dkernel_mul_eq_tsum hσ g hs1)
  rw [hfun, ← integral_tsum_of_summable_integral_norm
    (F := fun n : ℕ => dLineTerm N σ g s n)
    (fun n => integrable_dLineTerm hσ hσ0 hcont hC hdecay hs hs1 n)
    (summable_integral_norm_dLineTerm hσ0 hC hdecay hs hs1)]
  refine tsum_congr (fun n => ?_)
  unfold dLineTerm HlineAt
  rw [integral_const_mul]

/-- **The `D` action as a Dirichlet series.**  Both lines are expanded and the
two series added. -/
theorem Dapply_eq_tsum {N : ℕ} {α β C : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {h : ContourFun} (hC : 0 ≤ C)
    (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C / (1 + |t|) ^ 2)
    (hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    Dapply N α β s h
      = ∑' n : ℕ,
          -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * HcontourAt h α β n := by
  have h1 := Dapply_line_eq_tsum (N := N) (σ := α) (g := h.1) hα hα0 hcont1 hC hdecay1 hs hs1
  have h2 := Dapply_line_eq_tsum (N := N) (σ := β) (g := h.2) hβ hβ0 hcont2 hC hdecay2 hs hs1
  have hterm : ∀ (σ : ℝ) (g : ℝ → ℂ) (n : ℕ),
      (∫ t : ℝ, dLineTerm N σ g s n t)
        = -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * HlineAt g σ n := by
    intro σ g n
    unfold dLineTerm HlineAt
    rw [integral_const_mul]
  have hsα : Summable (fun n : ℕ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * HlineAt h.1 α n) :=
    (summable_integral_dLineTerm hα0 hC hdecay1 hs hs1).congr (fun n => hterm α h.1 n)
  have hsβ : Summable (fun n : ℕ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * HlineAt h.2 β n) :=
    (summable_integral_dLineTerm hβ0 hC hdecay2 hs hs1).congr (fun n => hterm β h.2 n)
  unfold Dapply
  rw [show (∫ t : ℝ, Dkernel N s (onLine α t) * h.1 t)
        = ∑' n : ℕ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * HlineAt h.1 α n from h1,
    show (∫ t : ℝ, Dkernel N s (onLine β t) * h.2 t)
        = ∑' n : ℕ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * HlineAt h.2 β n from h2,
    ← hsα.tsum_add hsβ]
  refine tsum_congr (fun n => ?_)
  unfold HcontourAt
  ring

end BandCollapse
