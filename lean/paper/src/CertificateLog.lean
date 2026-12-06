import DeltaN
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Rational enclosures for the logarithms in the numerical certificates -/
set_option autoImplicit false
namespace BandCollapse

/-- Lower Taylor polynomial for log((1+t)/(1-t)). -/
def logSeriesLower (t : ℚ) (d : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range d, t^(2*i+1)/(2*i+1)

/-- Upper endpoint including the explicit tail for 0 ≤ t < 1. -/
def logSeriesUpper (t : ℚ) (d : ℕ) : ℚ :=
  logSeriesLower t d + 2*(t^(2*d+1)/(1-t^2))

private theorem logSeries_encloses {t : ℚ} (ht : 0 ≤ t) (h1 : t < 1) (d : ℕ) :
    Real.log ((1+(t:ℝ))/(1-t)) ∈ Set.Icc (logSeriesLower t d : ℝ) (logSeriesUpper t d : ℝ) := by
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have h1' : (t:ℝ) < 1 := by exact_mod_cast h1
  have lo := Real.sum_range_le_log_div ht' h1' d
  have hi := Real.sum_range_sub_log_div_le (show |(t:ℝ)| < 1 by rwa [abs_of_nonneg ht']) d
  rw [abs_of_nonneg ht'] at hi
  have hi' := (abs_le.mp hi).2
  unfold logSeriesUpper logSeriesLower
  push_cast
  constructor <;> linarith

/-- Split n = 2^k y and reduce both logarithms to the previous series.
The certificate supplies k and d so kernel checking only needs rational
arithmetic. -/
theorem scaled_log_enclosure (n k d : ℕ) (hn : 2^k ≤ n) :
    let q := (n : ℚ)/2^k
    let t := (q-1)/(q+1)
    Real.log (n:ℝ) ∈ Set.Icc ((k * logSeriesLower (1/3) d + logSeriesLower t d : ℚ):ℝ)
      ((k * logSeriesUpper (1/3) d + logSeriesUpper t d : ℚ):ℝ) := by
  let q := (n:ℚ)/2^k
  let t := (q-1)/(q+1)
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℚ)^k)).2
    simpa using (Nat.cast_le.mpr hn : (((2:ℕ)^k:ℕ):ℚ) ≤ n)
  have hqt : 0 < q+1 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq) hqt.le
  have ht' : t < 1 := (div_lt_one hqt).2 (by linarith)
  have L := logSeries_encloses ht ht' d
  have L2 := logSeries_encloses (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num : (1:ℚ)/3 < 1) d
  have hratio : (1+t)/(1-t)=q := by dsimp [t]; field_simp; ring
  have h2 : (1+((1/3:ℚ):ℝ))/(1-((1/3:ℚ):ℝ)) = 2 := by norm_num
  rw [h2] at L2
  have hr : (1+(t:ℝ))/(1-t) = q := by exact_mod_cast hratio
  rw [hr] at L
  have h2pow : 0 < (2:ℝ)^k := by positivity
  have hqp : 0 < (q:ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have he : (n:ℝ) = 2^k*(q:ℝ) := by dsimp [q]; push_cast; field_simp
  rw [he,Real.log_mul h2pow.ne' hqp.ne',Real.log_pow]
  dsimp only
  push_cast
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left L2.1 (Nat.cast_nonneg k)) L.1,
    add_le_add (mul_le_mul_of_nonneg_left L2.2 (Nat.cast_nonneg k)) L.2⟩

/-- Enclosure with user-supplied outward-rounded endpoints. The small
rational comparisons can be checked by kernel reduction. -/
theorem check_log_enclosure (n k d : ℕ) (hn : 2^k ≤ n) (lo hi : ℚ)
    (hl : lo ≤ k*logSeriesLower (1/3) d + logSeriesLower
      ((((n:ℚ)/2^k)-1)/(((n:ℚ)/2^k)+1)) d)
    (hh : k*logSeriesUpper (1/3) d + logSeriesUpper
      ((((n:ℚ)/2^k)-1)/(((n:ℚ)/2^k)+1)) d ≤ hi) :
    Real.log (n:ℝ) ∈ Set.Icc (lo:ℝ) (hi:ℝ) :=
  ⟨(Rat.cast_le.mpr hl).trans (scaled_log_enclosure n k d hn).1,
    (scaled_log_enclosure n k d hn).2.trans (Rat.cast_le.mpr hh)⟩

theorem log_90014_enclosure : Real.log 90014 ∈ Set.Icc (11.407720492770:ℝ) 11.407720492771 := by
  exact_mod_cast check_log_enclosure 90014 16 16 (by decide) 11.407720492770 11.407720492771 (by decide +kernel) (by decide +kernel)

theorem log_90026_enclosure : Real.log 90026 ∈ Set.Icc (11.407853796480:ℝ) 11.407853796481 := by
  exact_mod_cast check_log_enclosure 90026 16 16 (by decide) 11.407853796480 11.407853796481 (by decide +kernel) (by decide +kernel)

theorem log_40022_enclosure : Real.log 40022 ∈ Set.Icc (10.597184581901:ℝ) 10.597184581902 := by
  exact_mod_cast check_log_enclosure 40022 15 16 (by decide) 10.597184581901 10.597184581902 (by decide +kernel) (by decide +kernel)

end BandCollapse
