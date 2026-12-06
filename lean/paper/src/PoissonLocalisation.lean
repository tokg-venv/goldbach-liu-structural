import Contour
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Poisson localisation for all real angular frequencies -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform
namespace BandCollapse

private def laplaceProfile (a x : ℝ) : ℂ := (Real.exp (-2*Real.pi*a*|x|) : ℝ)

private theorem integrable_laplaceProfile {a : ℝ} (ha : 0 < a) : Integrable (laplaceProfile a) := by
  apply (integrableOn_univ.mp ?_)
  rw [← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ from Set.Iic_union_Ioi),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_complex_Iic (a := ((2*Real.pi*a : ℝ):ℂ)) (by simp; positivity) 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp only [laplaceProfile,abs_of_nonpos (show x ≤ 0 from hx),Complex.ofReal_exp]
    congr 1; push_cast; ring
  · apply (integrableOn_exp_mul_complex_Ioi (a := ((-2*Real.pi*a : ℝ):ℂ)) (by simp; nlinarith [Real.pi_pos,mul_pos Real.pi_pos ha]) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp only [laplaceProfile,abs_of_pos (show 0 < x from hx),Complex.ofReal_exp,Complex.ofReal_mul]

private theorem fourier_laplaceProfile {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (laplaceProfile a) t = ((a/(Real.pi*(a^2+t^2)) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let F := fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*t)*Complex.I)*laplaceProfile a x
  let c := 2*(Real.pi:ℂ)*(a-t*Complex.I)
  let d := -2*(Real.pi:ℂ)*(a+t*Complex.I)
  have hc : 0 < c.re := by simp [c,Complex.mul_re,Complex.mul_im]; positivity
  have hd : d.re < 0 := by simp [d,Complex.mul_re,Complex.mul_im]; nlinarith [mul_pos Real.pi_pos ha]
  have hec : Set.EqOn F (fun x : ℝ => Complex.exp (c*x)) (Set.Iic 0) := by
    intro x hx
    simp only [F,laplaceProfile,abs_of_nonpos (show x ≤ 0 from hx),Complex.ofReal_exp,← Complex.exp_add]
    congr 1; dsimp [c]; push_cast; ring
  have hed : Set.EqOn F (fun x : ℝ => Complex.exp (d*x)) (Set.Ioi 0) := by
    intro x hx
    simp only [F,laplaceProfile,abs_of_pos (show 0 < x from hx),Complex.ofReal_exp,← Complex.exp_add]
    congr 1; dsimp [d]; push_cast; ring
  change (∫ x : ℝ, F x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi ((integrableOn_exp_mul_complex_Iic hc 0).congr_fun hec.symm measurableSet_Iic)
    ((integrableOn_exp_mul_complex_Ioi hd 0).congr_fun hed.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic hec,setIntegral_congr_fun measurableSet_Ioi hed,
    integral_exp_mul_complex_Iic hc,integral_exp_mul_complex_Ioi hd]
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd
  have hden : (a:ℂ)^2+(t:ℂ)^2 ≠ 0 := by exact_mod_cast (show a^2+t^2 ≠ 0 by positivity)
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  push_cast
  field_simp [hc0,hd0,hden]
  dsimp [c,d]
  ring_nf
  simp only [Complex.I_sq]
  ring


/-- Integrand of the arclength Poisson coefficient, at angular frequency L. -/
def poissonOsc (σ L t : ℝ) : ℂ :=
  Complex.exp (↑(-L*t)*Complex.I) * (((1+σ)^2+t^2)⁻¹ : ℝ)

theorem integrable_poissonOsc {σ : ℝ} (hσ : 0 < 1+σ) (L : ℝ) : Integrable (poissonOsc σ L) := by
  apply (integrable_inv_sq_add hσ).mono' (by unfold poissonOsc; fun_prop)
  filter_upwards with t
  simp only [poissonOsc,norm_mul, Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero,Real.exp_zero,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact le_rfl

/-- The Fourier integral of the Poisson weight on the complete line. -/
theorem integral_poissonOsc {σ : ℝ} (hσ : 0 < 1+σ) (L : ℝ) :
    ∫ t : ℝ, poissonOsc σ L t = ((Real.pi/(1+σ)*Real.exp (-(1+σ)*|L|) : ℝ) : ℂ) := by
  let a := 1+σ
  have ha : 0 < a := hσ
  have hF : Integrable (𝓕 (laplaceProfile a)) := by
    apply ((integrable_inv_sq_add hσ).ofReal.const_mul ((a/Real.pi : ℝ):ℂ)).congr
    apply ae_of_all _; intro t
    rw [fourier_laplaceProfile ha]
    dsimp [a]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hcont : Continuous (laplaceProfile a) := by unfold laplaceProfile; fun_prop
  have hv := (integrable_laplaceProfile ha).fourierInv_fourier_eq hF (hcont.continuousAt (x := -(L/(2*Real.pi))))
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,Real.fourier_real_eq_integral_exp_smul] at hv
  have he : (↑(a/Real.pi) : ℂ)*(∫ t : ℝ, poissonOsc σ L t) = laplaceProfile a (-(L/(2*Real.pi))) := by
    apply Eq.trans _ hv
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [fourier_laplaceProfile ha, smul_eq_mul]
    rw [show -2*Real.pi*t*(L/(2*Real.pi)) = -L*t by field_simp]
    unfold poissonOsc
    dsimp [a]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have heq : -2*Real.pi*a*|-(L/(2*Real.pi))| = -a*|L| := by
    rw [abs_neg,abs_div,abs_of_pos (show 0<2*Real.pi by positivity)]
    field_simp
  rw [laplaceProfile,heq] at he
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hapos : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  change _ = ((Real.pi/a*Real.exp (-a*|L|) : ℝ) : ℂ)
  push_cast at he ⊢
  linear_combination (norm := (field_simp [hpi,hapos]; ring)) (Real.pi/(a:ℂ))*he

/-- Proposition 4.2, including convergence of the symmetric truncations at
each real frequency L with the Fourier sign convention of the paper. -/
theorem tendsto_truncated_poisson {σ : ℝ} (hσ : 0 < 1+σ) (L : ℝ) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, poissonOsc σ L t) atTop
      (𝓝 ((Real.pi/(1+σ)*Real.exp (-(1+σ)*|L|) : ℝ) : ℂ)) := by
  rw [← integral_poissonOsc hσ L]
  exact intervalIntegral_tendsto_integral (integrable_poissonOsc hσ L) tendsto_neg_atTop_atBot tendsto_id

end BandCollapse
