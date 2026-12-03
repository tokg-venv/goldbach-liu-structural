import H0Seven12Shift
import BandVanishingWeighted
import LogDerivEuler
import Mathlib

/-!
# The Mellin contour-shift layer

Theorem 3.1 of Li--Liu is proved by expanding `g_χ = L'/L(1/2+s)` into its
Dirichlet series — which only converges for `Re s > 1/2` — and then moving the
integration back to the contour `Re s = α_N < 1/10`.  The paper's `GRH(N)`
hypothesis is exactly what keeps the shifted contour clear of zeros, so that
`g_χ` is holomorphic on `Re s > 0`.

This module builds the analytic layer that step needs:

* `mellinKernel_differentiableOn`: the kernel `s ↦ n^{-s} h(s)/(1+s)` is
  holomorphic on `Re s > 0` whenever `h` is;
* `norm_mellin_pow_le`: `‖n^{-(σ+it)}‖ ≤ 1` for `n ≥ 1`, `σ > 0`;
* `mellin_vertical_shift`: **the vertical line integral of the Mellin kernel
  does not depend on the line**, for `0 < a ≤ b`, whenever `h` decays like
  `(1+|t|)^{-2}` on the strip.

The shift itself is `H0Seven12Shift.vertical_contour_shift`, which was built for
the `(7.12)` contour and is reused here.

Nothing in this file assumes GRH: the GRH input appears only when the shifted
integrand is `g_χ`, in the next module.
-/

open MeasureTheory
open scoped Topology

namespace BandCollapse

/-! ## The Mellin kernel -/

/-- **Holomorphy of the Mellin kernel.**  For `n ≥ 1` and `h` holomorphic on
`Re s > 0`, the kernel `s ↦ n^{-s} h(s)/(1+s)` is holomorphic there. -/
lemma mellinKernel_differentiableOn {h : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re}) :
    DifferentiableOn ℂ (fun s : ℂ => (n : ℂ) ^ (-s) * (h s / (1 + s)))
      {w : ℂ | 0 < w.re} := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast hpos.ne'
  have hpow : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) := by
    have h1 : Differentiable ℂ (fun s : ℂ => (-s)) := by fun_prop
    exact h1.const_cpow (Or.inl hn0)
  have hlin : DifferentiableOn ℂ (fun s : ℂ => 1 + s) {w : ℂ | 0 < w.re} := by fun_prop
  have hden : ∀ s ∈ {w : ℂ | 0 < w.re}, (1 + s) ≠ 0 := by
    intro s hs h
    have h1 : s = -1 := by linear_combination h
    rw [h1] at hs
    norm_num at hs
  exact hpow.differentiableOn.mul (hhol.div hlin hden)

/-- `‖n^{-(σ+it)}‖ ≤ 1` for `n ≥ 1` and `σ > 0`. -/
lemma norm_mellin_pow_le {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) (hσ : 0 < σ) :
    ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this
  have hbase : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
  have hre : (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hre]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_neg hnpos.le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by linarith))

/-- `‖1 + σ + it‖ ≥ |t|`, hence `‖(1+σ+it)⁻¹‖ ≤ 1` for `|t| ≥ 1`, `σ > 0`. -/
lemma norm_inv_one_add_le {σ : ℝ} (_hσ : 0 < σ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖(1 + (σ : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have him : (1 + (σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hnorm : (1 : ℝ) ≤ ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    calc (1 : ℝ) ≤ |t| := ht
      _ = |(1 + (σ : ℂ) + (t : ℂ) * Complex.I).im| := by rw [him]
      _ ≤ ‖1 + (σ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  exact inv_le_one_of_one_le₀ hnorm

/-! ## The vertical contour shift for the Mellin kernel -/

/-- **Mellin contour shift.**  For `0 < a ≤ b`, `n ≥ 1`, and `h` holomorphic on
`Re s > 0` with decay `‖h(σ+it)‖ ≤ C(1+|t|)^{-2}` on the strip `a ≤ σ ≤ b`,

  `∫_t n^{-(a+it)} h(a+it)/(1+a+it) = ∫_t n^{-(b+it)} h(b+it)/(1+b+it)`.

This is the step that moves the Dirichlet series of `g_χ` from `Re s > 1/2`
(where it converges) back to the contour `Re s = α_N`. -/
theorem mellin_vertical_shift {h : ℂ → ℂ} {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hdecay : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ t : ℝ, (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
        * h ((a : ℂ) + (t : ℂ) * Complex.I) / (1 + (a : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t : ℝ, (n : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))
        * h ((b : ℂ) + (t : ℂ) * Complex.I) / (1 + (b : ℂ) + (t : ℂ) * Complex.I) := by
  have hdecay' : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖(fun s : ℂ => (n : ℂ) ^ (-s) * (h s / (1 + s))) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C / (1 + |t|) ^ 2 := by
    intro σ hσ t ht
    have hσpos : 0 < σ := lt_of_lt_of_le ha hσ.1
    have hp : ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 1 :=
      norm_mellin_pow_le hn σ t hσpos
    have hden : (1 : ℝ) ≤ ‖1 + ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have him : (1 + ((σ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
      calc (1 : ℝ) ≤ |t| := ht
        _ = |(1 + ((σ : ℂ) + (t : ℂ) * Complex.I)).im| := by rw [him]
        _ ≤ ‖1 + ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    have hq : ‖h ((σ : ℂ) + (t : ℂ) * Complex.I) / (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hden
    calc ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
          * (h ((σ : ℂ) + (t : ℂ) * Complex.I) / (1 + ((σ : ℂ) + (t : ℂ) * Complex.I)))‖
        = ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
          * ‖h ((σ : ℂ) + (t : ℂ) * Complex.I) / (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_mul _ _
      _ ≤ 1 * ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
          mul_le_mul hp hq (norm_nonneg _) zero_le_one
      _ = ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := one_mul _
      _ ≤ C / (1 + |t|) ^ 2 := hdecay σ hσ t ht
  have hshift := vertical_contour_shift
    (g := fun s : ℂ => (n : ℂ) ^ (-s) * (h s / (1 + s)))
    ha hab hC (mellinKernel_differentiableOn hn hhol) hdecay'
  have e1 : (∫ t : ℝ, (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
        * h ((a : ℂ) + (t : ℂ) * Complex.I) / (1 + (a : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t : ℝ, (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
        * (h ((a : ℂ) + (t : ℂ) * Complex.I) / (1 + ((a : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [show (fun t : ℝ => (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
          * h ((a : ℂ) + (t : ℂ) * Complex.I) / (1 + (a : ℂ) + (t : ℂ) * Complex.I))
        = fun t : ℝ => (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
          * (h ((a : ℂ) + (t : ℂ) * Complex.I) / (1 + ((a : ℂ) + (t : ℂ) * Complex.I))) from by
      funext t; ring]
  have e2 : (∫ t : ℝ, (n : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))
        * h ((b : ℂ) + (t : ℂ) * Complex.I) / (1 + (b : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t : ℝ, (n : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))
        * (h ((b : ℂ) + (t : ℂ) * Complex.I) / (1 + ((b : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [show (fun t : ℝ => (n : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))
          * h ((b : ℂ) + (t : ℂ) * Complex.I) / (1 + (b : ℂ) + (t : ℂ) * Complex.I))
        = fun t : ℝ => (n : ℂ) ^ (-((b : ℂ) + (t : ℂ) * Complex.I))
          * (h ((b : ℂ) + (t : ℂ) * Complex.I) / (1 + ((b : ℂ) + (t : ℂ) * Complex.I))) from by
      funext t; ring]
  rw [e1, e2, hshift]

/-! ## The line functional `H(n)` -/

/-- The paper's `H(n)` on the vertical line `Re s = σ`:
`∫_t n^{-(σ+it)} h(σ+it)/(1+σ+it) dt`. -/
noncomputable def HlineOf (h : ℂ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
    * h ((σ : ℂ) + (t : ℂ) * Complex.I) / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)

/-- **Line independence of `H(n)`.**  This is the statement that the paper's
`H(n)` is well defined on the contour: the value does not depend on which
vertical line of the strip is used. -/
theorem HlineOf_shift {h : ℂ → ℂ} {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hdecay : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    HlineOf h a n = HlineOf h b n :=
  mellin_vertical_shift ha hab hC hhol hdecay hn

end BandCollapse
