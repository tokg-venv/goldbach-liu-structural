import PLogDerivBounds
import H0Seven12Zeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # A zero-free strip bound for the prime-sum contour of Hexagon -/
set_option autoImplicit false
noncomputable section
open Metric Set
namespace BandCollapse

private theorem zeta_regularized_value {s : ℂ} (hs : s≠1) :
    riemannZeta₁ s = (s-1)*riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hs),one_mul]

/-- Removing the pole at one leaves a nonzero entire function on Re(s)>1/2. -/
theorem hexagon_zeta_regularized_nonzero {s : ℂ} (h : 1/2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases one : s=1
  · simp [one]
  rw [zeta_regularized_value one]
  apply mul_ne_zero (sub_ne_zero.mpr one)
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    grh_dirichletL_nonvanishing 1 (1:DirichletCharacter ℂ 1) s h (Or.inr one)

private theorem zeta_reg_norm {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 3*(1+‖s‖)^2 := by
  by_cases one : s=1
  · subst s; norm_num
  rw [zeta_regularized_value one,norm_mul]
  have n : 0 < ‖s-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr one)
  have h := mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos (by norm_num : (0:ℝ)<1/2) hs one) n.le
  calc
    _ ≤ ‖s-1‖*(‖s‖/‖s-1‖ + ‖s‖/(1/2)) := h
    _ = ‖s‖ + 2*‖s-1‖*‖s‖ := by field_simp
    _ ≤ ‖s‖ + 2*(‖s‖+1)*‖s‖ := by
      have le : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s (1:ℂ)
      gcongr
    _ ≤ _ := by nlinarith [sq_nonneg ‖s‖,norm_nonneg s]

/-- Polynomial control of the logarithmic derivative of the pole-removed
zeta function on the entire closed contour-shift strip, including its pole height. -/
theorem hexagon_regularized_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (3/4:ℝ) 2, ∀ t : ℝ,
      ‖logDeriv riemannZeta₁ ((σ:ℂ)+(t:ℂ)*Complex.I)‖ ≤ C*(4+|t|)^2 := by
  obtain ⟨B,hB,inv⟩ := exists_bound_inv_LFunction_two
  refine ⟨3 * B * 4 * (2*(11/8)/(1/32)/(1/32)),by positivity,?_⟩
  intro σ hσ t
  let S : ℂ := 2+(t:ℂ)*Complex.I
  let z : ℂ := (σ-2 : ℝ)
  let f := fun w : ℂ => riemannZeta₁ (w+S)
  have re : S.re=2 := by simp [S]
  have gap : ‖z‖+2*(1/32:ℝ) ≤ 11/8 := by
    simp only [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hσ.2)]
    linarith [hσ.1]
  have rpos : 0<(11/8:ℝ) := by norm_num
  have half (w : ℂ) (hw : w∈ball 0 (11/8:ℝ)) : 1/2 < (w+S).re := by
    rw [Complex.add_re,re]
    have := mem_ball_zero_iff.mp hw
    linarith [(neg_le_abs w.re).trans (Complex.abs_re_le_norm w)]
  have good (w : ℂ) (hw : w∈ball 0 (11/8:ℝ)) := hexagon_zeta_regularized_nonzero (half w hw)
  have ir : ‖(riemannZeta S)⁻¹‖ ≤ B := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using inv (1:DirichletCharacter ℂ 1) (s:=S) re.ge
  have S1 : S≠1 := by intro e; rw [e] at re; norm_num at re
  have sn : (1:ℝ) ≤ ‖S-1‖ := by
    have := Complex.re_le_norm (S-1)
    rw [Complex.sub_re,re,Complex.one_re] at this
    linarith
  have inv0 : ‖(f 0)⁻¹‖ ≤ B := by
    have b : ‖(S-1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ sn
    simpa [f,zeta_regularized_value S1,norm_mul,mul_comm] using
      mul_le_mul b ir (norm_nonneg _) zero_le_one
  let M := 3*B*(2*(4+|t|))^2
  have mp : 0<M := by dsimp [M]; positivity
  have size (w : ℂ) (hw : w∈ball 0 (11/8:ℝ)) : ‖w+S‖ ≤ 11/8+(2+|t|) := by
    apply (norm_add_le _ _).trans (add_le_add (mem_ball_zero_iff.mp hw).le _)
    simpa [S,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (2:ℂ) ((t:ℂ)*Complex.I)
  have hr (w : ℂ) (hw : w∈ball 0 (11/8:ℝ)) : Real.log ‖f w‖ - Real.log ‖f 0‖ ≤ M := by
    have nw := norm_pos_iff.mpr (good w hw);have n0 := norm_pos_iff.mpr (good 0 (mem_ball_self rpos))
    rw [← Real.log_div (by simpa [f] using nw.ne') (by simpa [f] using n0.ne')]
    apply (Real.log_le_self (by positivity : 0 ≤ ‖f w‖/‖f 0‖)).trans
    rw [div_eq_mul_inv,← norm_inv]
    have other : 1+‖w+S‖ ≤ 2*(4+|t|) := by linarith [size w hw,abs_nonneg t]
    calc
      _ ≤ (3*(1+‖w+S‖)^2)*B :=
        mul_le_mul (zeta_reg_norm (half w hw).le) inv0 (norm_nonneg _) (by positivity)
      _ ≤ (3*(2*(4+|t|))^2)*B := by gcongr
      _ = M := by dsimp [M]; ring
  have fd : Differentiable ℂ f := differentiable_riemannZeta₁.comp (differentiable_id.add_const S)
  have b := norm_logDeriv_disk (by norm_num : 0<(1/32:ℝ)) gap mp fd.differentiableOn good hr
  have eqpoint : z+S = (σ:ℂ)+(t:ℂ)*Complex.I := by dsimp [S,z]; push_cast; ring
  have derivf : deriv f z = deriv riemannZeta₁ (z+S) := by
    simpa [f,Function.comp_def] using
      ((differentiable_riemannZeta₁ (z+S)).hasDerivAt.comp z ((hasDerivAt_id z).add_const S)).deriv
  rw [← eqpoint]
  calc
    _ = ‖logDeriv f z‖ := by simp only [logDeriv_apply,derivf,f]
    _ ≤ _ := b
    _ = _ := by dsimp [M]; ring
end BandCollapse
