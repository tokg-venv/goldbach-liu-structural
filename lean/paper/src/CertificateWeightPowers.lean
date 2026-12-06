import CertificateWeightChords
import CertificateLog

/-! # Rational upper bounds for the energy weight -/
set_option autoImplicit false
namespace BandCollapse

/-- Integer powers certify a rational upper endpoint for x^(p/q). -/
private theorem rpow_upper_of_power_check (x U : ℚ) (p q : ℕ) (hx : 0<x) (hU : 0≤U)
    (hq : 0<q) (check : x^p ≤ U^q) :
    (x:ℝ)^((p:ℝ)/q) ≤ (U:ℝ) := by
  apply le_of_pow_le_pow_left₀ hq.ne' (Rat.cast_nonneg.mpr hU)
  have hh : (0:ℝ)<q := by exact_mod_cast hq
  rw [← Real.rpow_mul_natCast (Rat.cast_nonneg.mpr hx.le),div_mul_cancel₀ _ hh.ne',Real.rpow_natCast]
  exact_mod_cast check

/-- A fixed right endpoint X dominates the weight on the whole cell.
Below 1 the smaller exponent is the appropriate upper bound. -/
theorem certificate_weight_upper (X U V : ℚ) (p q : ℕ) (hX : 0<X) (hU : 0≤U) (hV : 0≤V)
    (hq : 0<q) (rootA : X^p ≤ U^q) (rootB : X ≤ V^4)
    {α : ℝ} (hα : 0≤α) (hstrip : α≤1/8)
    (exponent : if 1≤X then 2*α ≤ (p:ℝ)/q else (p:ℝ)/q ≤ 2*α)
    {x : ℝ} (hx : 0<x) (he : x≤X) :
    x^(2*α)/(1+x^(-2*((1/8:ℝ)-α))) ≤ ((U*V/(U+V):ℚ):ℝ) := by
  have Xpos : (0:ℝ) < X := Rat.cast_pos.mpr hX
  have hp := rpow_upper_of_power_check X U p q hX hU hq rootA
  have hv := rpow_upper_of_power_check X V 1 4 hX hV (by decide) (by simpa using rootB)
  have hA : (X:ℝ)^(2*α) ≤ U := by
    split_ifs at exponent with h
    · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) exponent).trans hp
    · exact (Real.rpow_le_rpow_of_exponent_ge Xpos (by exact_mod_cast (lt_of_not_ge h).le) exponent).trans hp
  have hB : (X:ℝ)^(1/4:ℝ) ≤ V := by simpa using hv
  let A := (X:ℝ)^(2*α)
  let B := (X:ℝ)^(1/4:ℝ)
  have ha : 0<A := Real.rpow_pos_of_pos Xpos _
  have hb : 0<B := Real.rpow_pos_of_pos Xpos _
  have huv : (0:ℝ)<(U:ℝ)+(V:ℝ) := add_pos (ha.trans_le hA) (hb.trans_le hB)
  apply (monotoneOn_certificate_weight hα hstrip hx Xpos he).trans
  dsimp only
  rw [show -2*((1/8:ℝ)-α)=2*α-1/4 by ring,Real.rpow_sub Xpos]
  change A/(1+A/B) ≤ _
  rw [show 1+A/B=(A+B)/B by field_simp; ring,div_div_eq_mul_div]
  push_cast
  apply (div_le_div_iff₀ (add_pos ha hb) huv).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hb.le (hb.trans_le hB).le),
    mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg ha.le (ha.trans_le hA).le)]

/-- Exponent brackets for the three actual Hardy strips. -/
theorem window_exponent_40022 :
    2/Real.log 40022 ∈ Set.Icc (10/53:ℝ) (47/249) := by
  obtain ⟨hl,hr⟩ := log_40022_enclosure
  have hp : (0:ℝ)<Real.log 40022 := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

theorem window_exponent_90014 :
    2/Real.log 90014 ∈ Set.Icc (44/251:ℝ) (27/154) := by
  obtain ⟨hl,hr⟩ := log_90014_enclosure
  have hp : (0:ℝ)<Real.log 90014 := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

theorem window_exponent_90026 :
    2/Real.log 90026 ∈ Set.Icc (44/251:ℝ) (27/154) := by
  obtain ⟨hl,hr⟩ := log_90026_enclosure
  have hp : (0:ℝ)<Real.log 90026 := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

end BandCollapse
