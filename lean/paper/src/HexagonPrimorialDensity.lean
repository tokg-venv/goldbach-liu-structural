import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Totient
import AnalyticNumberTheory.Mertens.Theorems

/-! # The density factor of the full primorial in the Hexagon progression -/
set_option autoImplicit false
open Filter
open scoped Topology
noncomputable section
namespace BandCollapse

theorem hexagon_primorial_density (z : ℕ) :
    ((primorial z).totient : ℝ) / primorial z = AnalyticNumberTheory.Mertens.primeProduct z := by
  have eqset : Nat.primesLE z = AnalyticNumberTheory.Mertens.primesUpTo z := by
    ext p
    rw [Nat.mem_primesLE,AnalyticNumberTheory.Mertens.mem_primesUpTo,and_comm]
  have h := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors (primorial z))
  push_cast at h
  rw [primeFactors_primorial,eqset] at h
  have hn : (primorial z:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primorial_ne_zero _)
  rw [div_eq_iff hn,mul_comm,h,AnalyticNumberTheory.Mertens.primeProduct]
  simp only [one_div]

/-- Quantitative Mertens estimate for the exact Euler totient in (5). -/
theorem hexagon_primorial_density_error :
    ∃ C > 0, ∀ z : ℕ, 2 ≤ z →
      |((primorial z).totient : ℝ) / primorial z - Real.exp (-Real.eulerMascheroniConstant) /
        Real.log z| ≤ C / (Real.log z)^2 := by
  simpa only [hexagon_primorial_density] using AnalyticNumberTheory.Mertens.primeProduct_mertens_nat

/-- The constant in Q/(φ(Q) log z) for Q equal to the full primorial. -/
theorem hexagon_primorial_totient_ratio_limit :
    Tendsto (fun z : ℕ => (primorial z:ℝ) / ((primorial z).totient * Real.log z))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨C,cp,bound⟩ := hexagon_primorial_density_error
  let k := Real.exp (-Real.eulerMascheroniConstant)
  let d := fun z : ℕ => ((primorial z).totient:ℝ) / primorial z
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz : Tendsto (fun z : ℕ => C/Real.log z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have small : Tendsto (fun z : ℕ => d z * Real.log z-k) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_ge_atTop (2:ℕ)] with z ge
    have l : 0<Real.log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
    have b := mul_le_mul_of_nonneg_right (bound z ge) l.le
    have eqn : d z * Real.log z - k = (d z - k/Real.log z)*Real.log z := by field_simp
    rw [Real.norm_eq_abs,eqn,abs_mul,abs_of_pos l]
    convert b using 1
    field_simp
  have base : Tendsto (fun z : ℕ => d z * Real.log z) atTop (𝓝 k) := by
    simpa using small.add (tendsto_const_nhds (x:=k))
  have inv := base.inv₀ (Real.exp_pos _).ne'
  simpa [d,k,Real.exp_neg,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using inv

end BandCollapse
