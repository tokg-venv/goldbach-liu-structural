import Mathlib

/-!
# Pointwise bound for the terms of the zero series (Lemma 3.4, step of (3.9))

For `s = σ + it` in a strip `0 < a ≤ σ ≤ b` and real `γ`,

  ‖1/(s - iγ) - 1/(3/2 - iγ)‖
    ≤ 4(a+1)(b+2)/a · (|t|+2) / ((1 + |t-γ|)(1 + |γ|)).

This is the basic estimate behind the paper's proof of (3.9); it is proved here
independently of any zero counting.
-/

namespace BandCollapse

open Complex


theorem norm_Zchi_term_le {s : ℂ} {γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσa : a ≤ s.re) (hσb : s.re ≤ b) :
    ‖(s - (γ : ℂ) * Complex.I)⁻¹ - (((3 / 2 : ℂ) - (γ : ℂ) * Complex.I))⁻¹‖
      ≤ (4 * (a + 1) * (b + 2) / a) *
          ((|s.im| + 2) / ((1 + |s.im - γ|) * (1 + |γ|))) := by
  set A : ℂ := s - (γ : ℂ) * Complex.I with hAdef
  set B : ℂ := (3 / 2 : ℂ) - (γ : ℂ) * Complex.I with hBdef
  have hAre : A.re = s.re := by simp [hAdef]
  have hAim : A.im = s.im - γ := by simp [hAdef]
  have hBre : B.re = 3 / 2 := by simp [hBdef]
  have hBim : B.im = -γ := by simp [hBdef]
  have hA0 : A ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hAre, Complex.zero_re] at this
    linarith
  have hB0 : B ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hBre, Complex.zero_re] at this
    norm_num at this
  have hdiff : A⁻¹ - B⁻¹ = (B - A) * (A * B)⁻¹ := by
    field_simp
  have hBA : B - A = (3 / 2 : ℂ) - s := by ring
  have hnum : ‖B - A‖ ≤ (b + 2) * (|s.im| + 2) := by
    rw [hBA]
    have h1 : ‖(3 / 2 : ℂ) - s‖ ≤ 3 / 2 + ‖s‖ := by
      calc ‖(3 / 2 : ℂ) - s‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ = 3 / 2 + ‖s‖ := by norm_num
    have h2 : ‖s‖ ≤ b + |s.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      have h3 : |s.re| = s.re := abs_of_nonneg (by linarith)
      rw [h3] at h
      linarith
    have h4 : b + |s.im| + 3 / 2 ≤ (b + 2) * (|s.im| + 2) := by
      have ht : (0 : ℝ) ≤ |s.im| := abs_nonneg _
      nlinarith [hab]
    linarith
  have hA_low : (a + |s.im - γ|) / 2 ≤ ‖A‖ := by
    have h1 : a ≤ ‖A‖ := by
      have := Complex.re_le_norm A
      rw [hAre] at this
      exact le_trans hσa this
    have h2 : |s.im - γ| ≤ ‖A‖ := by
      have := Complex.abs_im_le_norm A
      rw [hAim] at this
      exact this
    have h3 : max a |s.im - γ| ≤ ‖A‖ := max_le h1 h2
    have h4 : (a + |s.im - γ|) / 2 ≤ max a |s.im - γ| := by
      rcases le_total a |s.im - γ| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    linarith
  have hB_low : (1 + |γ|) / 2 ≤ ‖B‖ := by
    have h1 : (3 / 2 : ℝ) ≤ ‖B‖ := by
      have := Complex.re_le_norm B
      rw [hBre] at this
      exact this
    have h2 : |γ| ≤ ‖B‖ := by
      have := Complex.abs_im_le_norm B
      rw [hBim] at this
      simpa using this
    have h3 : (1 + |γ|) / 2 ≤ max (3 / 2 : ℝ) |γ| := by
      rcases le_total |γ| (3 / 2) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
    have h4 : max (3 / 2 : ℝ) |γ| ≤ ‖B‖ := max_le h1 h2
    linarith
  have hden : a * (1 + |s.im - γ|) * (1 + |γ|) / (4 * (a + 1)) ≤ ‖A‖ * ‖B‖ := by
    have hprod : ((a + |s.im - γ|) / 2) * ((1 + |γ|) / 2) ≤ ‖A‖ * ‖B‖ :=
      mul_le_mul hA_low hB_low (by positivity) (by positivity)
    have hkey : a * (1 + |s.im - γ|) * (1 + |γ|) / (4 * (a + 1))
        ≤ ((a + |s.im - γ|) / 2) * ((1 + |γ|) / 2) := by
      have ha1 : (0 : ℝ) < a + 1 := by linarith
      have hd : (0 : ℝ) ≤ |s.im - γ| := abs_nonneg _
      have hg : (0 : ℝ) ≤ 1 + |γ| := by positivity
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (a + 1))]
      have hsq : (0 : ℝ) ≤ a ^ 2 + |s.im - γ| := by positivity
      nlinarith [hsq]
    linarith
  have hABpos : (0 : ℝ) < ‖A‖ * ‖B‖ := by positivity
  have hCpos : (0 : ℝ) < a * (1 + |s.im - γ|) * (1 + |γ|) / (4 * (a + 1)) := by
    have h1 : (0 : ℝ) < 1 + |s.im - γ| := by positivity
    have h2 : (0 : ℝ) < 1 + |γ| := by positivity
    positivity
  rw [hdiff, norm_mul, norm_inv, norm_mul]
  rw [← div_eq_mul_inv]
  rw [show (4 * (a + 1) * (b + 2) / a) *
      ((|s.im| + 2) / ((1 + |s.im - γ|) * (1 + |γ|)))
      = ((b + 2) * (|s.im| + 2)) /
          (a * (1 + |s.im - γ|) * (1 + |γ|) / (4 * (a + 1))) by
    field_simp]
  rw [div_le_div_iff₀ hABpos hCpos]
  exact mul_le_mul hnum hden hCpos.le (by nlinarith [abs_nonneg s.im, ha, hab])

end BandCollapse