/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourDBlock

/-!
# Layer 2 of the `D` block: the quadratic form is a modulus, and `hD` is a theorem

`ContourDBlock` supplies the `D`-block functional `DquadForm` in the same
language as `Operator.TquadForm` (and, for the conjugation-free core, the
identification with Lemma 7.2's `Ddiag`).  This file does the analytic half:
it expands the kernel `ContourDBlock.DkernelC` into its Dirichlet series,
interchanges sum and integral twice, and obtains

    DquadForm N α β h = -∑'_n Λ(n)²/n · K(n) · conj (K(n))

**with no reality hypothesis**, where `K = KcontourAt h α β` is the contour
functional of the conjugate data.  The reason the result is a modulus and not a
square is the convention fixed in Round 154: the second slot of the kernel
carries `conj z`, so the outer conjugation of `TquadForm` produces
`n^{-1}·n^{-conj s}`, and `∫ n^{-conj s} g/(1+conj s) = conj(H_σ(conj ∘ g))`.

Together with the band-limit truncation (`Hweighted_eq_zero_of_integrable`) this
gives `hD_of_band`: the hypothesis `hD` of `Operator.T_quadForm_vanishes`, as a
theorem.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ArithmeticFunction
open scoped Topology

attribute [local instance] Classical.propDecidable

namespace BandCollapse

/-! ## 1. The functionals -/

/-- **The line functional** `H_σ(n) = ∫_t n^{-(σ+it)} g(t)/(1+σ+it) dt`, for data
`g` given as a function of the line parameter.  With `g t = h (σ+it)` this is
`ContourShiftMellin.HlineOf h σ n`. -/
noncomputable def HlineAt (g : ℝ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
    * g t / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)

/-- `HlineAt` is `HlineOf` for data read off a holomorphic function. -/
lemma HlineAt_eq_HlineOf (h : ℂ → ℂ) (σ : ℝ) (n : ℕ) :
    HlineAt (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) σ n = HlineOf h σ n := rfl

/-- `HlineAt` is `BandVanishing.Hweighted`, so the band-limit vanishing theorem
applies to it directly. -/
lemma HlineAt_eq_Hweighted (g : ℝ → ℂ) (σ : ℝ) (n : ℕ) :
    HlineAt g σ n = Hweighted σ g n := rfl

/-- **The two-line functional** `H(n) = H_α(n) + H_β(n)`. -/
noncomputable def HcontourAt (h : ContourFun) (α β : ℝ) (n : ℕ) : ℂ :=
  HlineAt h.1 α n + HlineAt h.2 β n

/-- **The conjugate-data line functional** `K_σ(n) = conj (H_σ(conj ∘ g)(n))`.
This is exactly what the second slot `conj z` of the kernel produces. -/
noncomputable def KAt (g : ℝ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  starRingEnd ℂ (HlineAt (fun t : ℝ => starRingEnd ℂ (g t)) σ n)

/-- **The contour functional of the conjugate data**, `K(n) = K_α(n) + K_β(n)`.
This is the `H` of the `hD` hypothesis. -/
noncomputable def KcontourAt (h : ContourFun) (α β : ℝ) (n : ℕ) : ℂ :=
  KAt h.1 α n + KAt h.2 β n

/-- The paper's pairing on `Γ_N`: the second line carries the complex conjugate
of the first line's data.  Recorded for completeness; with the Round 154
convention it is **not** needed — the conjugation lives in the kernel instead. -/
def MirrorContour (h : ContourFun) : Prop := h.2 = fun t : ℝ => starRingEnd ℂ (h.1 t)

/-! ## 2. The `n`-th term of the kernel on one line -/

/-- **The `n`-th term** of the `D`-kernel expansion against data `g` on the line
`σ + iℝ`, at the outer point `s`.  The second slot carries `conj z`. -/
noncomputable def dLineTerm (N : ℕ) (σ : ℝ) (g : ℝ → ℂ) (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
    * ((n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t
        / (1 + starRingEnd ℂ (onLine σ t)))

/-- `conj (n^w) = n^(conj w)` for `n : ℕ` (the exponent is conjugated, the base is
real). -/
lemma conj_cpow_natCast (n : ℕ) (w : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ w) = (n : ℂ) ^ (starRingEnd ℂ w) := by
  have hx : ((n : ℂ)).arg ≠ Real.pi := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  have h := Complex.conj_cpow (n : ℂ) (starRingEnd ℂ w) hx
  rw [Complex.conj_conj] at h
  rw [map_natCast] at h
  exact h.symm

/-- The kernel as a `tsum` with the division inside. -/
theorem DkernelC_eq_tsum (N : ℕ) (s z : ℂ) :
    DkernelC N s z
      = ∑' n : ℕ,
          -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + (s + starRingEnd ℂ z))))
            / ((1 + s) * (1 + starRingEnd ℂ z)) := by
  rw [DkernelC, DN_eq_tsum_nat]
  simp_rw [← diagCoeff_cast]
  rw [div_eq_mul_inv, ← tsum_neg, ← tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  rw [div_eq_mul_inv]

/-- **Pointwise expansion** of the kernel, in the two complex variables. -/
theorem DkernelC_mul_eq_tsum_gen {N : ℕ} (g : ℂ) {s z : ℂ}
    (hs1 : (1 : ℂ) + s ≠ 0) (hz1 : (1 : ℂ) + starRingEnd ℂ z ≠ 0) :
    DkernelC N s z * g
      = ∑' n : ℕ,
          -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * ((n : ℂ) ^ (-(starRingEnd ℂ z)) * g / (1 + starRingEnd ℂ z)) := by
  rw [DkernelC_eq_tsum, ← tsum_mul_right]
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [diagCoeff]
  · have hn : (n : ℂ) ≠ 0 := by
      have : 0 < n := h
      exact_mod_cast this.ne'
    have key : (n : ℂ) ^ (-(1 + (s + starRingEnd ℂ z)))
        = (n : ℂ) ^ (-(1 + s)) * (n : ℂ) ^ (-(starRingEnd ℂ z)) := by
      rw [show -(1 + (s + starRingEnd ℂ z))
          = -(1 + s) + (-(starRingEnd ℂ z)) by ring, Complex.cpow_add _ _ hn]
    rw [key]
    field_simp

/-- **Pointwise expansion** of the kernel against one line. -/
theorem DkernelC_mul_eq_tsum {N : ℕ} {σ : ℝ} (hσ : -1 < σ) (g : ℝ → ℂ) {s : ℂ}
    (hs1 : (1 : ℂ) + s ≠ 0) (t : ℝ) :
    DkernelC N s (onLine σ t) * g t = ∑' n : ℕ, dLineTerm N σ g s n t := by
  have hz1 : (1 : ℂ) + starRingEnd ℂ (onLine σ t) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [onLine] at this
    linarith
  rw [DkernelC_mul_eq_tsum_gen (g t) hs1 hz1]
  refine tsum_congr (fun n => ?_)
  unfold dLineTerm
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
    (1 : ℝ) ≤ ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  have hre : ((1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I).re = 1 + σ := by simp
  have h1 : |1 + σ| ≤ ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((1 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)
    rwa [hre] at this
  have h2 : (1 : ℝ) ≤ |1 + σ| := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + σ)]
    linarith
  linarith

/-- The same for the conjugated denominator. -/
lemma one_le_norm_one_add_conj {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    (1 : ℝ) ≤ ‖1 + starRingEnd ℂ (onLine σ t)‖ := by
  rw [show (1 : ℂ) + starRingEnd ℂ (onLine σ t)
      = starRingEnd ℂ (1 + (σ : ℂ) + (t : ℂ) * Complex.I) by
        simp only [map_add, map_one, onLine, add_assoc], RCLike.norm_conj]
  exact one_le_norm_one_add hσ t

/-- **Pointwise bound.** -/
lemma norm_dLineTerm_le {N : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) {C : ℝ} (hC : 0 ≤ C)
    {g : ℝ → ℂ} (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) (n : ℕ) (t : ℝ) :
    ‖dLineTerm N σ g s n t‖
      ≤ (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
          * ((1 + |t|) ^ 2)⁻¹ := by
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
    have hnorm : ‖(n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t)))‖ = (n : ℝ) ^ (-σ) := by
      rw [norm_cpow_neg_of_one_le hn1]
      congr 1
      simp [onLine]
    have h1s : (1 : ℝ) ≤ ‖1 + starRingEnd ℂ (onLine σ t)‖ := one_le_norm_one_add_conj hσ0 t
    have h1s0 : (0 : ℝ) < ‖1 + starRingEnd ℂ (onLine σ t)‖ := by linarith
    have hcoe0 : ‖(diagCoeff N n : ℂ)‖ = diagCoeff N n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (diagCoeff_nonneg N n)]
    have hfirst : ‖-((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / ((1 : ℂ) + s))‖
        = diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) / ‖(1 : ℂ) + s‖ := by
      rw [norm_neg, norm_div, norm_mul, hcoe0, norm_cpow_neg_of_one_le hn1 (1 + s)]
      congr 1
    have hsecond : ‖(n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t
          / (1 + starRingEnd ℂ (onLine σ t))‖
        = (n : ℝ) ^ (-σ) * ‖g t‖ / ‖1 + starRingEnd ℂ (onLine σ t)‖ := by
      rw [norm_div, norm_mul, hnorm]
    have hA0 : (0 : ℝ) ≤ diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) :=
      mul_nonneg (diagCoeff_nonneg N n) (Real.rpow_nonneg (by positivity) _)
    have hns : (n : ℝ) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
    have hstep : (n : ℝ) ^ (-σ) * ‖g t‖ / ‖1 + starRingEnd ℂ (onLine σ t)‖
        ≤ C * ((1 + |t|) ^ 2)⁻¹ := by
      rw [div_le_iff₀ h1s0]
      calc (n : ℝ) ^ (-σ) * ‖g t‖ ≤ 1 * (C * ((1 + |t|) ^ 2)⁻¹) := by
            gcongr
        _ ≤ (C * ((1 + |t|) ^ 2)⁻¹) * ‖1 + starRingEnd ℂ (onLine σ t)‖ := by
            nlinarith [h1s, mul_nonneg hC (by positivity : (0 : ℝ) ≤ ((1 + |t|) ^ 2)⁻¹)]
    calc ‖dLineTerm N σ g s n t‖
        = (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) / ‖(1 : ℂ) + s‖)
          * ((n : ℝ) ^ (-σ) * ‖g t‖ / ‖1 + starRingEnd ℂ (onLine σ t)‖) := by
          unfold dLineTerm
          rw [norm_mul, hfirst, hsecond]
      _ ≤ (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)) / ‖(1 : ℂ) + s‖)
          * (C * ((1 + |t|) ^ 2)⁻¹) := by
          gcongr
      _ = (C / ‖(1 : ℂ) + s‖) * (diagCoeff N n * (n : ℝ) ^ (-(1 + s.re)))
            * ((1 + |t|) ^ 2)⁻¹ := by
          field_simp

/-- Continuity of the `n`-th term in `t` (`n ≥ 1`). -/
lemma continuous_dLineTerm {N : ℕ} {σ : ℝ} (hσ : -1 < σ) {g : ℝ → ℂ}
    (hcont : Continuous g) {s : ℂ} (hs1 : (1 : ℂ) + s ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (dLineTerm N σ g s n) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this.ne'
  have hcp : Continuous fun t : ℝ =>
      (n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) := by
    have hin : Continuous fun t : ℝ => -(starRingEnd ℂ (onLine σ t)) := by
      have : Continuous (fun t : ℝ => onLine σ t) := by unfold onLine; fun_prop
      exact (Complex.continuous_conj.comp this).neg
    exact hin.const_cpow (Or.inl hn0)
  have hden : Continuous fun t : ℝ => (1 : ℂ) + starRingEnd ℂ (onLine σ t) := by
    have : Continuous (fun t : ℝ => onLine σ t) := by unfold onLine; fun_prop
    exact continuous_const.add (Complex.continuous_conj.comp this)
  have hne : ∀ t : ℝ, (1 : ℂ) + starRingEnd ℂ (onLine σ t) ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp [onLine] at this
    linarith
  have hA : Continuous fun _ : ℝ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / ((1 : ℂ) + s)) := continuous_const
  exact hA.mul ((hcp.mul hcont).div hden hne)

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

/-- **Summability of the integrated norms.** -/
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

/-- The integrated terms are summable. -/
lemma summable_integral_dLineTerm {N : ℕ} {σ C : ℝ} (hσ0 : 0 ≤ σ)
    {g : ℝ → ℂ} (hC : 0 ≤ C) (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    Summable (fun n : ℕ => ∫ t : ℝ, dLineTerm N σ g s n t) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => norm_integral_le_integral_norm _)
    (summable_integral_norm_dLineTerm hσ0 hC hdecay hs hs1)

/-! ## 4. The `D` action as a Dirichlet series -/

/-- **The second slot, integrated**: the `conj z` of the kernel turns the
`n`-integral into the conjugate-data line functional. -/
lemma integral_conj_line_eq (σ : ℝ) (g : ℝ → ℂ) (n : ℕ) :
    (∫ t : ℝ, (n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t
        / (1 + starRingEnd ℂ (onLine σ t)))
      = KAt g σ n := by
  unfold KAt HlineAt
  rw [← integral_conj]
  congr 1
  funext t
  simp only [map_div₀, map_mul, map_add, map_one, map_neg, Complex.conj_conj,
    conj_cpow_natCast, Complex.conj_ofReal, Complex.conj_I, onLine, add_assoc]

/-- **One line of the `D` action**, expanded into its Dirichlet series. -/
theorem Dapply_line_eq_tsum {N : ℕ} {σ C : ℝ} (hσ : -1 < σ) (hσ0 : 0 ≤ σ) {g : ℝ → ℂ}
    (hcont : Continuous g) (hC : 0 ≤ C) (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    (∫ t : ℝ, DkernelC N s (onLine σ t) * g t)
      = ∑' n : ℕ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * KAt g σ n := by
  have hfun : (fun t : ℝ => DkernelC N s (onLine σ t) * g t)
      = fun t : ℝ => ∑' n : ℕ, dLineTerm N σ g s n t :=
    funext (DkernelC_mul_eq_tsum hσ g hs1)
  rw [hfun, ← integral_tsum_of_summable_integral_norm
    (F := fun n : ℕ => dLineTerm N σ g s n)
    (fun n => integrable_dLineTerm hσ hσ0 hcont hC hdecay hs hs1 n)
    (summable_integral_norm_dLineTerm hσ0 hC hdecay hs hs1)]
  refine tsum_congr (fun n => ?_)
  rw [show (∫ t : ℝ, dLineTerm N σ g s n t)
      = ∫ t : ℝ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
          * ((n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t
              / (1 + starRingEnd ℂ (onLine σ t))) from
    integral_congr_ae (Filter.Eventually.of_forall (fun t => by
      unfold dLineTerm; ring))]
  rw [integral_const_mul, integral_conj_line_eq]

/-- **The `D` action as a Dirichlet series.** -/
theorem Dapply_eq_tsum {N : ℕ} {α β C : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {h : ContourFun} (hC : 0 ≤ C)
    (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C / (1 + |t|) ^ 2)
    (hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C / (1 + |t|) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hs1 : (1 : ℂ) + s ≠ 0) :
    Dapply N α β s h
      = ∑' n : ℕ,
          -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * KcontourAt h α β n := by
  have h1 := Dapply_line_eq_tsum (N := N) (σ := α) (g := h.1) hα hα0 hcont1 hC hdecay1 hs hs1
  have h2 := Dapply_line_eq_tsum (N := N) (σ := β) (g := h.2) hβ hβ0 hcont2 hC hdecay2 hs hs1
  have hterm : ∀ (σ : ℝ) (g : ℝ → ℂ) (n : ℕ),
      (∫ t : ℝ, dLineTerm N σ g s n t)
        = -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * KAt g σ n := by
    intro σ g n
    rw [show (∫ t : ℝ, dLineTerm N σ g s n t)
        = ∫ t : ℝ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * ((n : ℂ) ^ (-(starRingEnd ℂ (onLine σ t))) * g t
                / (1 + starRingEnd ℂ (onLine σ t))) from
      integral_congr_ae (Filter.Eventually.of_forall (fun t => by
        unfold dLineTerm; ring))]
    rw [integral_const_mul, integral_conj_line_eq]
  have hsα : Summable (fun n : ℕ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * KAt h.1 α n) :=
    (summable_integral_dLineTerm hα0 hC hdecay1 hs hs1).congr (fun n => hterm α h.1 n)
  have hsβ : Summable (fun n : ℕ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s)) * KAt h.2 β n) :=
    (summable_integral_dLineTerm hβ0 hC hdecay2 hs hs1).congr (fun n => hterm β h.2 n)
  unfold Dapply
  rw [show (∫ t : ℝ, DkernelC N s (onLine α t) * h.1 t)
        = ∑' n : ℕ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * KAt h.1 α n from h1,
    show (∫ t : ℝ, DkernelC N s (onLine β t) * h.2 t)
        = ∑' n : ℕ, -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + s)) / (1 + s))
            * KAt h.2 β n from h2,
    ← hsα.tsum_add hsβ]
  refine tsum_congr (fun n => ?_)
  unfold KcontourAt
  ring

/-! ## 5. The quadratic form: the outer conjugation -/

/-- The `n`-th term of the outer integral. -/
noncomputable def dOuterTerm (N : ℕ) (K : ℕ → ℂ) (σ : ℝ) (g : ℝ → ℂ) (n : ℕ) (τ : ℝ) : ℂ :=
  (starRingEnd ℂ
    (-((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + onLine σ τ)) / (1 + onLine σ τ)) * K n)) * g τ

/-- Pointwise bound of the outer term. -/
lemma norm_dOuterTerm_le {N : ℕ} {σ C M : ℝ} (hσ0 : 0 ≤ σ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {K : ℕ → ℂ} (hK : ∀ n : ℕ, ‖K n‖ ≤ M) {g : ℝ → ℂ}
    (hdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2) (n : ℕ) (τ : ℝ) :
    ‖dOuterTerm N K σ g n τ‖
      ≤ (C * M) * (diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) * ((1 + |τ|) ^ 2)⁻¹ := by
  have hdecay0 : ‖g τ‖ ≤ C * ((1 + |τ|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact hdecay τ
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
    have hzero : dOuterTerm N K σ g 0 τ = 0 := by
      unfold dOuterTerm
      rw [hcoe]
      simp
    rw [hzero, norm_zero, hcoe]
    simp
  · have hn1 : 1 ≤ n := h
    have hnorm : ‖(n : ℂ) ^ (-(1 + onLine σ τ))‖ = (n : ℝ) ^ (-(1 + σ)) := by
      rw [norm_cpow_neg_of_one_le hn1]
      congr 1
      simp [onLine]
    have h1s : (1 : ℝ) ≤ ‖1 + (onLine σ τ)‖ := by
      rw [show (1 : ℂ) + onLine σ τ = 1 + (σ : ℂ) + (τ : ℂ) * Complex.I by
        simp only [onLine]; ring]
      exact one_le_norm_one_add hσ0 τ
    have h1s0 : (0 : ℝ) < ‖1 + (onLine σ τ)‖ := by linarith
    have hcoe0 : ‖(diagCoeff N n : ℂ)‖ = diagCoeff N n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (diagCoeff_nonneg N n)]
    have hA : ‖-((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + onLine σ τ))
        / (1 + onLine σ τ)) * K n‖
        = diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) / ‖1 + (onLine σ τ)‖ * ‖K n‖ := by
      rw [norm_mul, norm_neg, norm_div, norm_mul, hcoe0, hnorm]
    have hA0 : (0 : ℝ) ≤ diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) :=
      mul_nonneg (diagCoeff_nonneg N n) (Real.rpow_nonneg (by positivity) _)
    have hstep1 : diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) / ‖1 + (onLine σ τ)‖
        ≤ diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) := by
      rw [div_le_iff₀ h1s0]
      calc diagCoeff N n * (n : ℝ) ^ (-(1 + σ))
          = (diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) * 1 := by ring
        _ ≤ (diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) * ‖1 + (onLine σ τ)‖ :=
            mul_le_mul_of_nonneg_left h1s hA0
    have hstep2 : (diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) / ‖1 + (onLine σ τ)‖) * ‖K n‖
        ≤ (diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) * M :=
      mul_le_mul hstep1 (hK n) (norm_nonneg _) hA0
    calc ‖dOuterTerm N K σ g n τ‖
        = (diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) / ‖1 + (onLine σ τ)‖ * ‖K n‖) * ‖g τ‖ := by
          unfold dOuterTerm
          rw [norm_mul, RCLike.norm_conj, hA]
      _ = ((diagCoeff N n * (n : ℝ) ^ (-(1 + σ)) / ‖1 + (onLine σ τ)‖) * ‖K n‖) * ‖g τ‖ := by
          ring
      _ ≤ ((diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) * M) * (C * ((1 + |τ|) ^ 2)⁻¹) :=
          mul_le_mul hstep2 hdecay0 (norm_nonneg _) (mul_nonneg hA0 hM)
      _ = (C * M) * (diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) * ((1 + |τ|) ^ 2)⁻¹ := by ring

/-- Continuity of the outer term. -/
lemma continuous_dOuterTerm {N : ℕ} {σ : ℝ} (hσ : -1 < σ) {K : ℕ → ℂ} {g : ℝ → ℂ}
    (hgcont : Continuous g) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (dOuterTerm N K σ g n) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this.ne'
  have hcp : Continuous fun τ : ℝ => (n : ℂ) ^ (-(1 + onLine σ τ)) := by
    have hin : Continuous fun τ : ℝ => -(1 + onLine σ τ) := by unfold onLine; fun_prop
    exact hin.const_cpow (Or.inl hn0)
  have hden : Continuous fun τ : ℝ => (1 : ℂ) + onLine σ τ := by unfold onLine; fun_prop
  have hne : ∀ τ : ℝ, (1 : ℂ) + onLine σ τ ≠ 0 := by
    intro τ h
    have := congrArg Complex.re h
    simp [onLine] at this
    linarith
  have hA : Continuous fun τ : ℝ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + onLine σ τ)) / (1 + onLine σ τ)) :=
    ((continuous_const.mul hcp).div hden hne).neg
  have hB : Continuous fun τ : ℝ =>
      -((diagCoeff N n : ℂ) * (n : ℂ) ^ (-(1 + onLine σ τ)) / (1 + onLine σ τ)) * K n :=
    hA.mul continuous_const
  exact (Complex.continuous_conj.comp hB).mul hgcont

/-- Each outer term is integrable. -/
lemma integrable_dOuterTerm {N : ℕ} {σ C M : ℝ} (hσ : -1 < σ) (hσ0 : 0 ≤ σ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) {K : ℕ → ℂ} (hK : ∀ n : ℕ, ‖K n‖ ≤ M) {g : ℝ → ℂ} (hgcont : Continuous g)
    (hgdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2) (n : ℕ) :
    Integrable (dOuterTerm N K σ g n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hzero : dOuterTerm N K σ g 0 = fun _ => 0 := by
      funext τ
      unfold dOuterTerm
      have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
      rw [hcoe]
      simp
    rw [hzero]
    exact integrable_zero _ _ _
  · refine Integrable.mono'
      (integrable_dLineMajorant
        ((C * M) * (diagCoeff N n * (n : ℝ) ^ (-(1 + σ)))))
      (continuous_dOuterTerm hσ hgcont h).aestronglyMeasurable ?_
    filter_upwards with τ
    exact norm_dOuterTerm_le hσ0 hC hM hK hgdecay n τ

/-- Summability of the integrated norms of the outer terms. -/
lemma summable_integral_norm_dOuterTerm {N : ℕ} {σ C M : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) {K : ℕ → ℂ} (hK : ∀ n : ℕ, ‖K n‖ ≤ M) {g : ℝ → ℂ}
    (hgdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2) :
    Summable (fun n : ℕ => ∫ τ : ℝ, ‖dOuterTerm N K σ g n τ‖) := by
  have hbase : Summable (fun n : ℕ => diagCoeff N n * (n : ℝ) ^ (-(1 + σ))) := by
    have := summable_DNmajorant (N := N) (σ := σ) hσ
    simpa [diagCoeff] using this
  have hmaj : Summable (fun n : ℕ =>
      (C * M) * (diagCoeff N n * (n : ℝ) ^ (-(1 + σ)))
        * (∫ τ : ℝ, ((1 + |τ|) ^ 2)⁻¹)) := by
    have := hbase.mul_left ((C * M) * ∫ τ : ℝ, ((1 + |τ|) ^ 2)⁻¹)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun τ => norm_nonneg _))
    (fun n => ?_) hmaj
  calc ∫ τ : ℝ, ‖dOuterTerm N K σ g n τ‖
      ≤ ∫ τ : ℝ, (C * M) * (diagCoeff N n * (n : ℝ) ^ (-(1 + σ)))
          * ((1 + |τ|) ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun τ => norm_nonneg _))
          (integrable_dLineMajorant _) (Filter.Eventually.of_forall (fun τ => ?_))
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          simp only []
          have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
          have hzero : dOuterTerm N K σ g 0 τ = 0 := by
            unfold dOuterTerm
            rw [hcoe]
            simp
          rw [hzero, norm_zero, hcoe]
          simp
        · exact norm_dOuterTerm_le (le_of_lt hσ) hC hM hK hgdecay n τ
    _ = (C * M) * (diagCoeff N n * (n : ℝ) ^ (-(1 + σ)))
          * (∫ τ : ℝ, ((1 + |τ|) ^ 2)⁻¹) := by
        rw [integral_const_mul]

/-- The integrated outer terms are summable. -/
lemma summable_integral_dOuterTerm {N : ℕ} {σ C M : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) {K : ℕ → ℂ} (hK : ∀ n : ℕ, ‖K n‖ ≤ M) {g : ℝ → ℂ}
    (hgdecay : ∀ t : ℝ, ‖g t‖ ≤ C / (1 + |t|) ^ 2) :
    Summable (fun n : ℕ => ∫ τ : ℝ, dOuterTerm N K σ g n τ) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => norm_integral_le_integral_norm _)
    (summable_integral_norm_dOuterTerm hσ hC hM hK hgdecay)

/-- **The `n`-th integrated outer term.** -/
lemma integral_dOuterTerm_eq {N : ℕ} {σ : ℝ} (K : ℕ → ℂ) (g : ℝ → ℂ) (n : ℕ) :
    (∫ τ : ℝ, dOuterTerm N K σ g n τ)
      = -((diagCoeff N n : ℂ) * (n : ℂ)⁻¹) * (starRingEnd ℂ (K n)) * KAt g σ n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
    have hzero : dOuterTerm N K σ g 0 = fun _ : ℝ => 0 := by
      funext τ
      unfold dOuterTerm
      rw [hcoe]
      simp
    rw [hzero, integral_zero, hcoe]
    simp
  · have hn0 : (n : ℂ) ≠ 0 := by
      have : 0 < n := hn
      exact_mod_cast this.ne'
    have hpt : ∀ τ : ℝ, dOuterTerm N K σ g n τ
        = -((diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (starRingEnd ℂ (K n)))
            * ((n : ℂ) ^ (-(starRingEnd ℂ (onLine σ τ))) * g τ
                / (1 + starRingEnd ℂ (onLine σ τ))) := by
      intro τ
      unfold dOuterTerm
      simp only [map_mul, map_neg, map_div₀, map_add, map_one, Complex.conj_ofReal,
        conj_cpow_natCast]
      rw [show -(1 + starRingEnd ℂ (onLine σ τ))
          = -(1 : ℂ) + (-(starRingEnd ℂ (onLine σ τ))) by ring,
        Complex.cpow_add _ _ hn0, Complex.cpow_neg_one]
      ring
    rw [show (∫ τ : ℝ, dOuterTerm N K σ g n τ)
        = ∫ τ : ℝ, -((diagCoeff N n : ℂ) * (n : ℂ)⁻¹ * (starRingEnd ℂ (K n)))
            * ((n : ℂ) ^ (-(starRingEnd ℂ (onLine σ τ))) * g τ
                / (1 + starRingEnd ℂ (onLine σ τ))) from
      integral_congr_ae (Filter.Eventually.of_forall hpt)]
    rw [integral_const_mul, integral_conj_line_eq]
    ring

/-- **The quadratic form of the `D` block is a modulus.**  No reality hypothesis:
the conjugation in the second slot of the kernel is what makes it so. -/
theorem DquadForm_eq_tsum {N : ℕ} {α β C M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα1 : -1 < α) (hβ1 : -1 < β) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {h : ContourFun} (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C / (1 + |t|) ^ 2)
    (hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C / (1 + |t|) ^ 2)
    (hKb : ∀ n : ℕ, ‖KcontourAt h α β n‖ ≤ M) :
    DquadForm N α β h
      = -∑' n : ℕ, (diagCoeff N n : ℂ) * (n : ℂ)⁻¹
          * (KcontourAt h α β n) * (starRingEnd ℂ (KcontourAt h α β n)) := by
  have hs1α : ∀ τ : ℝ, (1 : ℂ) + onLine α τ ≠ 0 := by
    intro τ h
    have := congrArg Complex.re h
    simp [onLine] at this
    linarith
  have hs1β : ∀ τ : ℝ, (1 : ℂ) + onLine β τ ≠ 0 := by
    intro τ h
    have := congrArg Complex.re h
    simp [onLine] at this
    linarith
  have hreα : ∀ τ : ℝ, (0 : ℝ) < (onLine α τ).re := by
    intro τ; simpa [onLine] using hα
  have hreβ : ∀ τ : ℝ, (0 : ℝ) < (onLine β τ).re := by
    intro τ; simpa [onLine] using hβ
  -- the outer integrals are series of `dOuterTerm`
  have houter1 : (∫ τ : ℝ, (starRingEnd ℂ (Dapply N α β (onLine α τ) h)) * h.1 τ)
      = ∑' n : ℕ, ∫ τ : ℝ, dOuterTerm N (KcontourAt h α β) α h.1 n τ := by
    rw [show (fun τ : ℝ => (starRingEnd ℂ (Dapply N α β (onLine α τ) h)) * h.1 τ)
        = fun τ : ℝ => ∑' n : ℕ, dOuterTerm N (KcontourAt h α β) α h.1 n τ from by
      funext τ
      rw [Dapply_eq_tsum hα1 hβ1 (le_of_lt hα) (le_of_lt hβ) hC hcont1 hcont2 hdecay1
        hdecay2 (hreα τ) (hs1α τ), Complex.conj_tsum, ← tsum_mul_right]
      rfl]
    rw [integral_tsum_of_summable_integral_norm
      (F := fun n : ℕ => dOuterTerm N (KcontourAt h α β) α h.1 n)
      (fun n => integrable_dOuterTerm hα1 (le_of_lt hα) hC hM hKb hcont1 hdecay1 n)
      (summable_integral_norm_dOuterTerm hα hC hM hKb hdecay1)]
  have houter2 : (∫ τ : ℝ, (starRingEnd ℂ (Dapply N α β (onLine β τ) h)) * h.2 τ)
      = ∑' n : ℕ, ∫ τ : ℝ, dOuterTerm N (KcontourAt h α β) β h.2 n τ := by
    rw [show (fun τ : ℝ => (starRingEnd ℂ (Dapply N α β (onLine β τ) h)) * h.2 τ)
        = fun τ : ℝ => ∑' n : ℕ, dOuterTerm N (KcontourAt h α β) β h.2 n τ from by
      funext τ
      rw [Dapply_eq_tsum hα1 hβ1 (le_of_lt hα) (le_of_lt hβ) hC hcont1 hcont2 hdecay1
        hdecay2 (hreβ τ) (hs1β τ), Complex.conj_tsum, ← tsum_mul_right]
      rfl]
    rw [integral_tsum_of_summable_integral_norm
      (F := fun n : ℕ => dOuterTerm N (KcontourAt h α β) β h.2 n)
      (fun n => integrable_dOuterTerm hβ1 (le_of_lt hβ) hC hM hKb hcont2 hdecay2 n)
      (summable_integral_norm_dOuterTerm hβ hC hM hKb hdecay2)]
  have hsα : Summable (fun n : ℕ => ∫ τ : ℝ,
      dOuterTerm N (KcontourAt h α β) α h.1 n τ) :=
    summable_integral_dOuterTerm hα hC hM hKb hdecay1
  have hsβ : Summable (fun n : ℕ => ∫ τ : ℝ,
      dOuterTerm N (KcontourAt h α β) β h.2 n τ) :=
    summable_integral_dOuterTerm hβ hC hM hKb hdecay2
  unfold DquadForm
  rw [houter1, houter2, ← hsα.tsum_add hsβ, ← tsum_neg]
  refine tsum_congr (fun n => ?_)
  rw [integral_dOuterTerm_eq, integral_dOuterTerm_eq]
  unfold KcontourAt
  ring

/-! ## 6. Band-limit truncation and `hD` -/

/-- `conj` commutes with integrability. -/
lemma integrable_conj {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun t : ℝ => starRingEnd ℂ (g t)) := by
  refine Integrable.mono' hg.norm ?_ ?_
  · exact Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable
  · filter_upwards with t
    rw [RCLike.norm_conj]

/-- `conj` preserves the frequency support (the band is symmetric). -/
lemma FourierSupported_conj {Ξ : ℝ} {g : ℝ → ℂ} (hg : FourierSupported Ξ g) :
    FourierSupported Ξ (fun t : ℝ => starRingEnd ℂ (g t)) := by
  intro ξ hξ
  have hsym : lineFourier (fun t : ℝ => starRingEnd ℂ (g t)) ξ
      = starRingEnd ℂ (lineFourier g (-ξ)) := by
    unfold lineFourier
    rw [show (∫ t : ℝ, starRingEnd ℂ (g t)
          * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
        = ∫ t : ℝ, starRingEnd ℂ
            (g t * Complex.exp (-(Complex.I * ((-ξ) : ℂ) * (t : ℂ)))) from
      integral_congr_ae (Filter.Eventually.of_forall (fun t => by
        simp only []
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
        ring))]
    rw [integral_conj]
    simp only [Complex.ofReal_neg]
  rw [hsym, hg (-ξ) (by simpa using hξ)]
  simp

/-- **`K_σ(n)` vanishes beyond the band.** -/
lemma KAt_eq_zero_of_band {Ξ σ : ℝ} (hσ : -1 < σ) {g : ℝ → ℂ}
    (hgint : Integrable g) (hb : FourierSupported Ξ g) {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    KAt g σ n = 0 := by
  unfold KAt
  rw [HlineAt_eq_Hweighted, Hweighted_eq_zero_of_integrable hσ (integrable_conj hgint)
    (FourierSupported_conj hb) hn]
  simp

/-- **`K(n)` vanishes beyond the band** on the two-line contour. -/
lemma KcontourAt_eq_zero_of_band {Ξ α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {h : ContourFun}
    (hint1 : Integrable h.1) (hint2 : Integrable h.2)
    (hb1 : FourierSupported Ξ h.1) (hb2 : FourierSupported Ξ h.2)
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    KcontourAt h α β n = 0 := by
  unfold KcontourAt
  rw [KAt_eq_zero_of_band hα hint1 hb1 hn, KAt_eq_zero_of_band hβ hint2 hb2 hn,
    add_zero]

/-- **`hD` is a theorem.**  For band-limited contour data on the two-line contour,

  `-DquadForm N α β h = ∑_{1 ≤ m ≤ M, (m,N)=1} Λ(m)²/m · K(m) · conj (K(m))`,

which is exactly the hypothesis `hD` of `Operator.T_quadForm_vanishes` with
`quadD := fun h => -DquadForm N α β h` and `H := fun h m => KcontourAt h α β m`.
No reality hypothesis: the conjugation in the second slot of the kernel is what
makes the block a modulus. -/
theorem hD_of_band {N M : ℕ} {α β C K : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα1 : -1 < α) (hβ1 : -1 < β) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {h : ContourFun} (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C / (1 + |t|) ^ 2)
    (hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C / (1 + |t|) ^ 2)
    (hKb : ∀ n : ℕ, ‖KcontourAt h α β n‖ ≤ K)
    (hband : ∀ n : ℕ, M < n → KcontourAt h α β n = 0) :
    -DquadForm N α β h
      = ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => Nat.Coprime m N),
          (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * (KcontourAt h α β m)
            * (starRingEnd ℂ (KcontourAt h α β m)) := by
  rw [DquadForm_eq_tsum hα hβ hα1 hβ1 hC hK hcont1 hcont2 hdecay1 hdecay2 hKb, neg_neg]
  have h0 : (diagCoeff N 0 : ℂ) * ((0 : ℕ) : ℂ)⁻¹ * (KcontourAt h α β 0)
      * (starRingEnd ℂ (KcontourAt h α β 0)) = 0 := by
    have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
    rw [hcoe]
    simp
  rw [tsum_eq_sum_Icc_of_zero h0 (fun n hn => by rw [hband n hn]; simp)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hcop : Nat.Coprime m N
  · rw [ite_eq_left hcop, diagCoeff_cast, ite_eq_left hcop]
    ring
  · rw [ite_eq_right hcop]
    have hcoe : diagCoeff N m = 0 := by unfold diagCoeff; rw [ite_eq_right hcop]
    rw [hcoe]
    simp

/-- **The `hD` hypothesis of `Operator.T_quadForm_vanishes`, as a theorem**,
in exactly the shape that `T_quadForm_vanishes` expects: `quadD` is
`fun h => -DquadForm N α β h` and `H` is `fun h m => KcontourAt h α β m`.  The
class hypotheses are bundled in `hclass`. -/
theorem hD_holds {N M : ℕ} {α β C K : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα1 : -1 < α) (hβ1 : -1 < β) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hclass : ∀ h : ContourFun, Continuous h.1 ∧ Continuous h.2 ∧
      (∀ t : ℝ, ‖h.1 t‖ ≤ C / (1 + |t|) ^ 2) ∧
      (∀ t : ℝ, ‖h.2 t‖ ≤ C / (1 + |t|) ^ 2) ∧
      (∀ n : ℕ, ‖KcontourAt h α β n‖ ≤ K) ∧
      (∀ n : ℕ, M < n → KcontourAt h α β n = 0)) :
    ∀ h : ContourFun, -DquadForm N α β h
      = ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => Nat.Coprime m N),
          (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * (KcontourAt h α β m)
            * (starRingEnd ℂ (KcontourAt h α β m)) := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hclass h
  exact hD_of_band hα hβ hα1 hβ1 hC hK h1 h2 h3 h4 h5 h6

end BandCollapse

