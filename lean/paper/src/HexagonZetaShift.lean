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

/-- Logarithmic growth on the full strip, uniform also at height zero. -/
theorem hexagon_regularized_logDeriv_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (3/4:ℝ) 2, ∀ t : ℝ,
      ‖logDeriv riemannZeta₁ ((σ:ℂ)+(t:ℂ)*Complex.I)‖ ≤ C*(1+Real.log (4+|t|)) := by
  obtain ⟨B,hB,inv⟩ := exists_bound_inv_LFunction_two
  refine ⟨(3+12*B) * (2*(11/8)/(1/32)/(1/32)),by positivity,?_⟩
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
  let T := 4+|t|
  have t4 : 4 ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have tp : 0 < T := by linarith
  have logt : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let M := (3+12*B)*(1+Real.log T)
  have mp : 0<M := by dsimp only [M]; positivity
  have size (w : ℂ) (hw : w∈ball 0 (11/8:ℝ)) : ‖w+S‖ ≤ 11/8+(2+|t|) := by
    apply (norm_add_le _ _).trans (add_le_add (mem_ball_zero_iff.mp hw).le _)
    simpa [S,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (2:ℂ) ((t:ℂ)*Complex.I)
  have hr (w : ℂ) (hw : w∈ball 0 (11/8:ℝ)) : Real.log ‖f w‖ - Real.log ‖f 0‖ ≤ M := by
    have nw := norm_pos_iff.mpr (good w hw);have n0 := norm_pos_iff.mpr (good 0 (mem_ball_self rpos))
    rw [← Real.log_div (by simpa [f] using nw.ne') (by simpa [f] using n0.ne')]
    apply (Real.log_le_log (div_pos nw n0) (y:=(12*B)*T^2) ?_).trans
    · rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      have lb := Real.log_le_self (by positivity : 0≤12*B)
      dsimp only [M]
      norm_num only [Nat.cast_ofNat]
      rw [mul_add,mul_one]
      exact add_le_add (lb.trans (by linarith))
        (mul_le_mul_of_nonneg_right (by linarith) logt)
    rw [div_eq_mul_inv,← norm_inv]
    have other : 1+‖w+S‖ ≤ 2*(4+|t|) := by linarith [size w hw,abs_nonneg t]
    calc
      _ ≤ (3*(1+‖w+S‖)^2)*B :=
        mul_le_mul (zeta_reg_norm (half w hw).le) inv0 (norm_nonneg _) (by positivity)
      _ ≤ (3*(2*(4+|t|))^2)*B := by gcongr
      _ = (12*B)*T^2 := by dsimp [T]; ring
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
    _ = _ := by dsimp only [M,T]; ring

/-- Polynomial control retained for callers needing a power majorant. -/
theorem hexagon_regularized_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (3/4:ℝ) 2, ∀ t : ℝ,
      ‖logDeriv riemannZeta₁ ((σ:ℂ)+(t:ℂ)*Complex.I)‖ ≤ C*(4+|t|)^2 := by
  obtain ⟨C, hC, bound⟩ := hexagon_regularized_logDeriv_log_bound
  refine ⟨C,hC,fun σ hσ t => (bound σ hσ t).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  have := Real.log_le_self (by positivity : 0 ≤ 4+|t|)
  nlinarith [abs_nonneg t,sq_nonneg |t|]

/-- On a closed strip a fixed distance from the pole, the ordinary logarithmic
derivative grows at most linearly with height. -/
theorem hexagon_zeta_logDeriv_away :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, s.re ∈ Icc (3/4:ℝ) 2 → 1/4 ≤ ‖s-1‖ →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C*(4+|s.im|) := by
  obtain ⟨C,cp,reg⟩ := hexagon_regularized_logDeriv_log_bound
  refine ⟨2*C+1,by positivity,?_⟩
  intro s hs gap
  have ss : s≠1 := by rintro rfl; norm_num at gap
  have nz : riemannZeta s ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      grh_dirichletL_nonvanishing 1 (1:DirichletCharacter ℂ 1) s (by linarith [hs.1]) (Or.inr ss)
  have loc : riemannZeta₁ =ᶠ[nhds s] (fun w : ℂ => (w-1)*riemannZeta w) := by
    filter_upwards [eventually_ne_nhds ss] with w hw using zeta_regularized_value hw
  have lin : HasDerivAt (fun w : ℂ => w-1) 1 s := (hasDerivAt_id s).sub_const (1:ℂ)
  have eq := (logDeriv_congr_nhds loc).self_of_nhds
  rw [logDeriv_fun_mul (f:=fun w : ℂ => w-1) (g:=riemannZeta) s (sub_ne_zero.mpr ss) nz lin.differentiableAt (differentiableAt_riemannZeta ss)] at eq
  have dlin : logDeriv (fun w : ℂ => w-1) s = (s-1)⁻¹ := by
    simpa only [logDeriv_apply,one_div] using congrArg (fun u : ℂ => u/(s-1)) lin.deriv
  rw [dlin] at eq
  have inv : ‖(s-1)⁻¹‖ ≤ 4 := by
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    exact gap
  have bd := reg s.re hs s.im
  rw [Complex.re_add_im] at bd
  change ‖logDeriv riemannZeta s‖ ≤ _
  have hh : logDeriv riemannZeta s = logDeriv riemannZeta₁ s - (s-1)⁻¹ := by rw [eq]; ring
  rw [hh]
  refine (norm_sub_le _ _).trans ((add_le_add bd inv).trans ?_)
  have ht : 1+Real.log (4+|s.im|) ≤ 2*(4+|s.im|) := by
    linarith [Real.log_le_self (by positivity : 0 ≤ 4+|s.im|), abs_nonneg s.im]
  calc
    _ ≤ C*(2*(4+|s.im|))+4 := by gcongr
    _ ≤ (2*C+1)*(4+|s.im|) := by linarith [abs_nonneg s.im]

end BandCollapse
