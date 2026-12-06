import VariationalGreen
import KAppendixRiesz
import Hardy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The Dirichlet energy of the Li–Liu test window -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

/-- Actual spectral norm of the Riesz density as a local Dirichlet energy.
The Green coordinate is ψ(u)=φ(u)/√u. -/
theorem riesz_weighted_norm_eq_energy {N α β : ℝ} {φ : ℝ → ℝ} (hN : 0 < N) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ y : ℝ, (rieszAngularProfile N α β φ y)^2 * hardyWeight α β y) =
    (1/(2*Real.pi)) * ∫ u in Set.Ioi (0:ℝ),
      (N*u)^(2*α)*u^3 / (1+(N*u)^(-2*(β-α))) * (deriv (fun x : ℝ => φ x/Real.sqrt x) u)^2 := by
  let G := fun y => (rieszAngularProfile N α β φ y)^2 * hardyWeight α β y
  let ψ := fun x : ℝ => φ x/Real.sqrt x
  let Φ := fun x : ℝ => Real.sqrt x * φ x
  have window (u : ℝ) (hu : 0 < u) : Φ u - u*deriv Φ u = -u^2*deriv ψ u := by
    have hel (x : ℝ) (hx : 0 < x) : Φ x = x*ψ x := by
      dsimp [Φ,ψ]
      field_simp [(Real.sqrt_pos.mpr hx).ne']
      rw [Real.sq_sqrt hx.le]; ring
    have hev : Φ =ᶠ[𝓝 u] fun x => x*ψ x := (lt_mem_nhds hu).mono fun x hx => hel x hx
    have hψ : DifferentiableAt ℝ ψ u := (hφ.differentiable (by simp) u).div (Real.hasDerivAt_sqrt hu.ne').differentiableAt (Real.sqrt_pos.mpr hu).ne'
    have hd : HasDerivAt (fun z => z*ψ z) (1*ψ u + u*deriv ψ u) u := (hasDerivAt_id u).mul hψ.hasDerivAt
    rw [hev.deriv_eq,hd.deriv,hel u hu]
    ring
  have val (u : ℝ) (hu : 0 < u) : u⁻¹ * G (-(Real.log N + Real.log u)) =
      1/(2*Real.pi) * ((N*u)^(2*α)*u^3 / (1+(N*u)^(-2*(β-α))) * (deriv ψ u)^2) := by
    have hNu := mul_pos hN hu
    rw [← Real.log_mul hN.ne' hu.ne']
    have he : Real.exp (- -(Real.log (N*u)))/N = u := by rw [neg_neg,Real.exp_log hNu]; field_simp
    dsimp only [G]
    rw [rieszAngularProfile_eq_window hN hφ,he]
    change u⁻¹ * (((Φ u-u*deriv Φ u)/(Real.sqrt (2*Real.pi) * hardyWeight α β (-Real.log (N*u))))^2 * _) = _
    rw [window u hu]
    have hw := hardyWeight_pos α β (-Real.log (N*u))
    have hp : 0 < 2*Real.pi := by positivity
    have heq : u⁻¹ * ((-u^2*deriv ψ u/(Real.sqrt (2*Real.pi) * hardyWeight α β (-Real.log (N*u))))^2 *
        hardyWeight α β (-Real.log (N*u))) =
        (1/(2*Real.pi))*u^3*(deriv ψ u)^2*(hardyWeight α β (-Real.log (N*u)))⁻¹ := by
      rw [div_pow,mul_pow (Real.sqrt _),Real.sq_sqrt hp.le]
      field_simp
    rw [heq,inv_hardyWeight_neg_log hNu]
    ring
  have subst : (∫ u in Set.Ioi (0:ℝ), u⁻¹ * G (-(Real.log N + Real.log u))) = ∫ y : ℝ, G y := by
    rw [show (∫ u in Set.Ioi (0:ℝ), u⁻¹ * G (-(Real.log N+Real.log u))) =
        ∫ y : ℝ, G (-(Real.log N+y)) from integral_comp_log_Ioi_zero (fun y => G (-(Real.log N+y)))]
    exact (integral_add_left_eq_self (fun x => G (-x)) (Real.log N)).trans (integral_neg_eq_self G volume)
  rw [← integral_const_mul]
  exact subst.symm.trans (setIntegral_congr_fun measurableSet_Ioi (fun u hu => val u hu))

/-- Exact sum of the squared boundary norms of the Riesz test for any
smooth real window with compact support separated from zero. -/
theorem riesz_contour_norm_eq_energy {N α β a b : ℝ} {φ : ℝ → ℝ} (hN : 0 < N) (ha : 0 < a)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : ∀ u, u ∉ Set.Icc a b → φ u = 0) :
    let f := fun y : ℝ => (rieszAngularProfile N α β φ y : ℂ)
    (∫ t : ℝ, ‖UH f (onLine α t)‖^2) + (∫ t : ℝ, ‖UH f (onLine β t)‖^2) =
    (1/(2*Real.pi)) * ∫ u in Set.Ioi (0:ℝ),
      (N*u)^(2*α)*u^3 / (1+(N*u)^(-2*(β-α))) * (deriv (fun x : ℝ => φ x/Real.sqrt x) u)^2 := by
  let g := rieszAngularProfile N α β φ
  let f := fun y => (g y : ℂ)
  obtain ⟨hgs,hgc⟩ := rieszAngularProfile_smooth_compact (α := α) (β := β) hN ha hφ hs
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp hgs
  have hfc : HasCompactSupport f := hgc.comp_left (show Complex.ofReal 0 = 0 by rfl)
  have hI (σ : ℝ) : Integrable (fun y => ‖f y‖^2*Real.exp (2*σ*y)) := by
    have hc := (hfs.continuous.norm.pow 2).mul (Real.continuous_exp.comp
      (show Continuous (fun y : ℝ => 2*σ*y) from continuous_const.mul continuous_id))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (K := tsupport f) hfc
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  dsimp only
  change (∫ t : ℝ, ‖UH f ((α:ℂ)+t*Complex.I)‖^2) + (∫ t : ℝ, ‖UH f ((β:ℂ)+t*Complex.I)‖^2) = _
  rw [hardy_isometry hfs hfc,hardy_isometry hfs hfc,← integral_add (hI α) (hI β),
    ← riesz_weighted_norm_eq_energy (α := α) (β := β) hN hφ]
  apply integral_congr_ae
  filter_upwards with y
  simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs,hardyWeight,g,mul_add]

end BandCollapse
