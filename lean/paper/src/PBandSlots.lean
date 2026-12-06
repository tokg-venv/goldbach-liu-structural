import PLogDerivBounds
import ContourPIdent
import BandTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Euler evaluation of the P block on complex band-limited data

Conjugating the trace on a vertical line reflects the frequency variable and
changes its exponential weight. The two lines may have different densities. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

private theorem holBand_deriv_by_parts {Ψ : ℝ → ℂ} (hc : HasCompactSupport Ψ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ) (s : ℂ) :
    (2*Real.pi*s)*holBand Ψ s = -holBand (deriv Ψ) s := by
  let k : ℂ := 2*Real.pi*s
  let E := fun x : ℝ => Complex.exp (k*(x:ℂ))
  have he (x : ℝ) : HasDerivAt E (k*E x) x := by
    simpa [E,mul_comm] using ((Complex.ofRealCLM.hasDerivAt.const_mul k).cexp (x := x))
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  have hψ := hs.differentiable (by simp)
  have hψ' : Continuous (deriv Ψ) := (hs.continuous_deriv (by simp))
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := Ψ) (v := E)
    (fun x _ => (hψ x).hasDerivAt) (fun x _ => he x)
    ((hs.continuous.mul (continuous_const.mul hE)).integrable_of_hasCompactSupport (hc.mul_right))
    ((hψ'.mul hE).integrable_of_hasCompactSupport (hc.deriv.mul_right))
    ((hs.continuous.mul hE).integrable_of_hasCompactSupport (hc.mul_right))
  have heq (x : ℝ) : E x = Complex.exp (2*Real.pi*(x:ℂ)*s) := by dsimp [E,k]; ring_nf
  unfold holBand
  rw [← integral_const_mul]
  simpa only [heq,k,mul_left_comm,mul_assoc,mul_comm] using h

/-- Uniform rapid decay of the actual transform of any smooth compactly supported
frequency density on each closed vertical strip. -/
theorem holBand_strip_decay {a b : ℝ} (n : ℕ) {Ψ : ℝ → ℂ} (hc : HasCompactSupport Ψ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      (1+|t|)^n * ‖holBand Ψ ((σ:ℂ)+(t:ℂ)*Complex.I)‖ ≤ C := by
  induction n generalizing Ψ with
  | zero =>
    let U := fun x : ℝ => ‖Ψ x‖ * (Real.exp (2*Real.pi*x*a) + Real.exp (2*Real.pi*x*b))
    have hu : Integrable U := (hs.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
      (hc.norm.mul_right)
    refine ⟨∫ x, U x, integral_nonneg (fun x => by dsimp [U]; positivity), ?_⟩
    intro σ hσ t
    simp only [pow_zero,one_mul,holBand]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg _ _ (ae_of_all _ fun x => ?_)
    · exact ae_of_all _ fun _ => norm_nonneg _
    · exact hu
    · simp only [norm_mul,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have he : (2*(Real.pi:ℂ)*(x:ℂ)*((σ:ℂ)+(t:ℂ)*Complex.I)).re = 2*Real.pi*x*σ := by simp
      rw [he]
      by_cases hx : 0 ≤ 2*Real.pi*x
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2 hx)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hσ.1 (le_of_not_ge hx))).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih hc hs
    obtain ⟨D,hD,J⟩ := ih hc.deriv (hs.deriv' (n := (⊤ : ℕ∞)))
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro σ hσ t
    let s := (σ:ℂ)+(t:ℂ)*Complex.I
    have ht : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have hk : |t| ≤ ‖(2*(Real.pi:ℂ)*s)‖ := by
      rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three]) (norm_nonneg s)]
    have hmul := mul_le_mul_of_nonneg_right hk (norm_nonneg (holBand Ψ s))
    rw [← norm_mul, holBand_deriv_by_parts hc hs s,norm_neg] at hmul
    calc
      _ = (1+|t|)^n * ‖holBand Ψ s‖ + (1+|t|)^n * (|t| * ‖holBand Ψ s‖) := by rw [pow_succ]; ring
      _ ≤ C+D := add_le_add (H σ hσ t) ((mul_le_mul_of_nonneg_left hmul (by positivity)).trans (J σ hσ t))

/-- The finite Euler evaluation on one line for any smooth band-limited density,
without character holomorphy, vertical growth or test-function decay as inputs. -/
theorem gchi_single_slot_of_density {N M : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {σ Ξ : ℝ} (hσ : 0 < σ) (hΞ : 0 ≤ Ξ) (hM : Real.exp Ξ < (M : ℝ) + 1)
    {Ψ : ℝ → ℂ} (hc : HasCompactSupport Ψ) (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    (∫ t : ℝ, gchi N χ (onLine σ t) * holBand Ψ (onLine σ t) / (1+onLine σ t)) =
      -∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
        ((n : ℂ)^(-(1/2 : ℂ))) * HlineOf (holBand Ψ) σ n := by
  let b := max σ 1
  have hσb : σ ≤ b := le_max_left _ _
  have hb1 : 1/2 < b := by dsimp [b]; linarith [le_max_right σ 1]
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨C,hC,H⟩ := exists_gchi_log_bound_strip (N := N) (b := b) hσ
  obtain ⟨A,hA,hA'⟩ := holBand_strip_decay (a := σ) (b := b) 4 hc hs
  obtain ⟨D,hD,hD'⟩ := holBand_strip_decay (a := σ) (b := b) 2 hc hs
  simp only [onLine, ← add_assoc]
  apply gchi_single_slot_finite hN χ hσ hσb hb1 hC.le hA hD (differentiableOn_gchi_of_ne_one hχ)
  · intro u hu t
    have ht : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
    have hlog := Real.log_nonneg ht
    have hL := Real.log_le_log (by positivity : 0 < |t|+2) (le_mul_of_one_le_left (by positivity) hNr)
    exact (H hχ u hu t).trans ((mul_le_mul_of_nonneg_left hL hC.le).trans (le_mul_of_one_le_right
      (mul_nonneg hC.le (hlog.trans hL)) (by linarith)))
  · exact holBand_differentiableOn hc hs
  · exact (show Differentiable ℂ (holBand Ψ) from holBand_differentiableAt hc hs).continuous
  · intro u hu t _
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hA' u hu t)
  · intro u hu t
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hD' u hu t)
  · intro n hn
    exact holBand_HlineOf_eq_zero hc hs hΞ hb (by linarith) (hM.trans_le (by exact_mod_cast (Nat.succ_le_of_lt hn)))

/-- Reflected density for the conjugate of a test function on one specified line. -/
def reflectedLineDensity (σ : ℝ) (Ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (starRingEnd ℂ (Ψ (-x))) * Complex.exp (-4*(Real.pi:ℂ)*σ*x)

theorem holBand_reflectedLineDensity (σ t : ℝ) (Ψ : ℝ → ℂ) :
    holBand (reflectedLineDensity σ Ψ) (onLine σ t) = starRingEnd ℂ (holBand Ψ (onLine σ t)) := by
  unfold holBand
  rw [← integral_conj]
  rw [← MeasureTheory.integral_neg_eq_self (fun x : ℝ => starRingEnd ℂ
    (Ψ x * Complex.exp (2*Real.pi*(x:ℂ)*(onLine σ t))))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [reflectedLineDensity,map_mul,← Complex.exp_conj]
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  simp [onLine, map_ofNat]
  ring

theorem gchi_single_slot_conj_of_density {N M : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {σ Ξ : ℝ} (hσ : 0 < σ) (hΞ : 0 ≤ Ξ) (hM : Real.exp Ξ < (M : ℝ) + 1)
    {Ψ : ℝ → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    (∫ t : ℝ, gchi N χ (onLine σ t) * starRingEnd ℂ (holBand Ψ (onLine σ t)) / (1+onLine σ t)) =
      -∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
        ((n : ℂ)^(-(1/2 : ℂ))) * HlineAt (fun t => starRingEnd ℂ (holBand Ψ (onLine σ t))) σ n := by
  let Φ := reflectedLineDensity σ Ψ
  have hΦc : HasCompactSupport Φ := HasCompactSupport.intro (K := Set.Icc (-(bandRadius Ξ)) (bandRadius Ξ))
    isCompact_Icc (fun x hx => by
      have hp : bandRadius Ξ < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
      simp [Φ,reflectedLineDensity,hb (-x) (by simpa using hp)])
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    apply ContDiff.mul (Complex.conjCLE.contDiff.comp (hs.comp contDiff_neg))
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hΦb (x : ℝ) (hx : bandRadius Ξ < |x|) : Φ x = 0 := by
    simp [Φ,reflectedLineDensity,hb (-x) (by simpa using hx)]
  have eq (t : ℝ) := holBand_reflectedLineDensity σ t Ψ
  simp_rw [← eq]
  exact gchi_single_slot_of_density hχ hσ hΞ hM hΦc hΦs hΦb

/-- The arithmetic quadratic form of two possibly different smooth band-limited
densities, with the exact conjugation produced by the P kernel. -/
theorem PquadForm_conj_eq_quadForm_of_densities {N M : ℕ} [NeZero N] {α β Ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΞ : 0 ≤ Ξ) (hM : Real.exp Ξ < (M : ℝ) + 1)
    {Φ Ψ : ℝ → ℂ} (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΦb : ∀ x, bandRadius Ξ < |x| → Φ x = 0) (hΨb : ∀ x, bandRadius Ξ < |x| → Ψ x = 0) :
    let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
    PquadForm N α β (conjContour h) = quadForm M (HcontourAt (conjContour h) α β) (charFactorNat N) := by
  classical
  dsimp only
  let h : ContourFun := (fun t => holBand Φ (onLine α t),fun t => holBand Ψ (onLine β t))
  let H := HcontourAt (conjContour h) α β
  rw [← charSum_sq_eq_quadForm]
  unfold PquadForm
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  by_cases hχ : χ.Odd
  · simp only [hχ,ite_true]
    have e1 := gchi_single_slot_conj_of_density (N := N) (oddCharacter_ne_one hχ) hα hΞ hM hΦs hΦb
    have e2 := gchi_single_slot_conj_of_density (N := N) (oddCharacter_ne_one hχ) hβ hΞ hM hΨs hΨb
    have es : Pslot N α β (conjContour h) χ = -∑ n ∈ Finset.Icc 1 M, slotCoeff H n * χ (n : ZMod N) := by
      rw [← Pslot_conjContour]
      change (∫ t, gchi N χ (onLine α t) * starRingEnd ℂ (holBand Φ (onLine α t)) / (1+onLine α t)) +
        (∫ t, gchi N χ (onLine β t) * starRingEnd ℂ (holBand Ψ (onLine β t)) / (1+onLine β t)) = _
      rw [e1,e2,← neg_add,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [H,HcontourAt,h,conjContour,slotCoeff,cpow_neg_half_eq_inv_sqrt]
      ring
    change ((‖Pslot N α β (conjContour h) χ‖ : ℝ) : ℂ)^2 = _
    rw [es,norm_neg]
  · simp [hχ]

end BandCollapse
