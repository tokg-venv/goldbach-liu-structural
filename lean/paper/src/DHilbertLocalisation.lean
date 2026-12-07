import DHilbertSchmidt

/-! # Quantitative Poisson localisation of the Hilbert–Schmidt series -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The nonnegative contribution of one ordered pair after both contour
integrals in Theorem 4.1 have been performed. -/
def dHSPair (N : ℕ) (σ τ : ℝ) (p : ℕ × ℕ) : ℝ :=
  let L := |Real.log p.1 - Real.log p.2|
  let mass := dHSWeight N (σ+τ) p.1 * dHSWeight N (σ+τ) p.2
  mass * ((Real.pi/(1+σ))*(Real.pi/(1+τ))) * Real.exp (-((1+σ)+(1+τ))*L)

/-- The actual full-line integral in Section 4 is the sum of the real,
nonnegative pair contributions. -/
theorem dHS_eq_real_pair_sum (N : ℕ) {σ τ : ℝ} (hσ : 0<σ) (hτ : 0<τ) :
    (∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2 ∂volume.prod volume) =
      ∑' p, dHSPair N σ τ p := by
  apply Complex.ofReal_injective
  rw [dHS_factor_complete_lines N hσ hτ, Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  dsimp [dHSPair]
  rw [show -((1+σ)+(1+τ))*|Real.log p.1-Real.log p.2| =
      -(1+σ)*|Real.log p.1-Real.log p.2| + -(1+τ)*|Real.log p.1-Real.log p.2| by ring,Real.exp_add]
  push_cast
  ring

/-- Keeping the ordered pairs with logarithmic distance at most R produces
a lower bound for the actual squared norm. The omitted mass is bounded by
an explicit exponential times the square of the absolutely convergent Dirichlet mass. -/
theorem dHS_log_window_error (N : ℕ) {σ τ R : ℝ} (hσ : 0<σ) (hτ : 0<τ) :
    let I := ∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2 ∂volume.prod volume
    let kept := ∑' p : ℕ × ℕ, if |Real.log p.1-Real.log p.2| ≤ R then dHSPair N σ τ p else 0
    I-kept ∈ Set.Icc 0 (((Real.pi/(1+σ))*(Real.pi/(1+τ))) *
      Real.exp (-(2+σ+τ)*R) * (∑' n, dHSWeight N (σ+τ) n)^2) := by
  let a := (1+σ)+(1+τ)
  let C := (Real.pi/(1+σ))*(Real.pi/(1+τ))
  let c := dHSWeight N (σ+τ)
  let dist := fun p : ℕ × ℕ => |Real.log p.1-Real.log p.2|
  let m := fun p : ℕ × ℕ => c p.1*c p.2
  let keep := fun p => if dist p ≤ R then dHSPair N σ τ p else 0
  let tail := fun p => if dist p ≤ R then 0 else dHSPair N σ τ p
  have hc (n : ℕ) : 0≤c n := by
    dsimp [c,dHSWeight]
    exact mul_nonneg (diagCoeff_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hh : Summable (fun n => ‖c n‖) := by
    simpa only [Real.norm_of_nonneg (hc _)] using
      (show Summable c from summable_DNmajorant (by linarith : 0<σ+τ))
  have hm : Summable m := summable_mul_of_summable_norm hh hh
  have hC : 0≤C := by dsimp [C]; positivity
  have ha : 0≤a := by dsimp [a]; linarith
  have mpos (p) : 0 ≤ m p := mul_nonneg (hc _) (hc _)
  have eq (p) : dHSPair N σ τ p = m p*C*Real.exp (-a*dist p) := rfl
  have hp (p) : 0≤dHSPair N σ τ p := by rw [eq]; exact mul_nonneg (mul_nonneg (mpos p) hC) (Real.exp_pos _).le
  have near (p) : dHSPair N σ τ p ≤ m p*C := by
    rw [eq]
    exact mul_le_of_le_one_right (mul_nonneg (mpos _) hC)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)))
  have hk : Summable keep := Summable.of_nonneg_of_le
    (fun p => by dsimp only [keep]; split <;> first | exact hp p | exact le_rfl) (fun p => by
      dsimp only [keep]; split
      · exact near _
      · exact mul_nonneg (mpos _) hC) (hm.mul_right C)
  have tailpos (p) : 0≤tail p := by dsimp only [tail]; split <;> first | exact hp p | exact le_rfl
  have far (p) : tail p ≤ m p*(C*Real.exp (-a*R)) := by
    dsimp only [tail]
    split
    · exact mul_nonneg (mpos _) (mul_nonneg hC (Real.exp_pos _).le)
    next h =>
      rw [eq]
      calc
        _ ≤ (m p*C)*Real.exp (-a*R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr ha))) (mul_nonneg (mpos p) hC)
        _ = _ := mul_assoc _ _ _
  have htail := Summable.of_nonneg_of_le tailpos far (hm.mul_right (C*Real.exp (-a*R)))
  have splitMass : (∑' p, dHSPair N σ τ p) = (∑' p, keep p)+(∑' p, tail p) := by
    rw [←hk.tsum_add htail]
    apply tsum_congr
    intro p
    by_cases h : dist p ≤ R <;> simp [keep,tail,h]
  change (∫ z : ℝ × ℝ, _ ∂volume.prod volume) - (∑' p, keep p) ∈ _
  rw [dHS_eq_real_pair_sum N hσ hτ,splitMass,add_sub_cancel_left]
  refine ⟨tsum_nonneg tailpos,?_⟩
  calc
    (∑' p, tail p) ≤ ∑' p, m p*(C*Real.exp (-a*R)) :=
      htail.tsum_le_tsum far (hm.mul_right _)
    _ = _ := by
      rw [tsum_mul_right, ←tsum_mul_tsum_of_summable_norm hh hh]
      dsimp [C,a,c]
      rw [show (1+σ)+(1+τ) = 2+σ+τ by ring]
      ring

end BandCollapse
