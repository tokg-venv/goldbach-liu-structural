import CertificateWitnessBound
import CertificateLog
import Mathlib.Data.Nat.Sqrt

/-! # The arithmetic sum on the exact certificate samples -/
set_option autoImplicit false
noncomputable section
open ArithmeticFunction
namespace BandCollapse

/-- Both interpolated factors of an arithmetic atom are rational. The
square root in the physical upper window is kept separate. -/
def packedAtomCoefficient (d : SectionSevenData) (m n : ℕ) : ℚ :=
  rationalMeshSample d.lowerNodes.val d.lowerValues.val d.lowerNodes.lastIndex m *
    rationalMeshSample d.upperNodes.val d.upperValues.val d.upperNodes.lastIndex ((n:ℚ)/d.modulus)

def packedArithmeticAtom (d : SectionSevenData) (m n : ℕ) : ℝ :=
  packedAtomCoefficient d m n * vonMangoldt m * vonMangoldt n * Real.sqrt ((n:ℝ)/d.modulus)

/-- The normalization and sign of the archive's finite sum, including
both independent shift limits and a rational interpolation at every m. -/
theorem packed_lambdaSum_eq (d : SectionSevenData) (M Lp Lm : ℕ)
    (hN : 0<d.modulus) (valid : d.admissible=true) :
    lambdaSum d.modulus M Lp Lm
      (fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u))
      (fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u) =
    (1/(d.modulus:ℝ)) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime d.modulus),
      ((∑ k ∈ Finset.Icc 1 Lp, packedArithmeticAtom d m (m+k*d.modulus))-
       (∑ k ∈ Finset.Icc 1 Lm, packedArithmeticAtom d m (k*d.modulus-m))) := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at valid
  have hn : (d.modulus:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have hχ (j : ℕ) : packedInterpolant d.upperNodes d.upperValues ((j:ℝ)/d.modulus) =
      (rationalMeshSample d.upperNodes.val d.upperValues.val d.upperNodes.lastIndex ((j:ℚ)/d.modulus):ℝ) := by
    convert rationalMeshSample_correct (v := d.upperValues.val) (sampleVector_strictMono valid.1.2) ((j:ℚ)/d.modulus) using 2 <;> push_cast <;> rfl
  unfold lambdaSum
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  rw [show (d.modulus:ℝ)*(m/d.modulus)=(m:ℝ) by field_simp,show packedInterpolant d.lowerNodes d.lowerValues m =
    (rationalMeshSample d.lowerNodes.val d.lowerValues.val d.lowerNodes.lastIndex m:ℝ) by
      simpa [packedInterpolant,SampleVector.lastIndex] using rationalMeshSample_correct (v := d.lowerValues.val)
        (sampleVector_strictMono valid.1.1) (m:ℚ),mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;>
    rw [hχ,packedArithmeticAtom,packedAtomCoefficient,Rat.cast_mul] <;> ring

/-- Exact integer bracket on sqrt(n/N), on a grid of denominator s. -/
theorem scaled_sqrt_ratio (n N s : ℕ) (hn : 0<N) (hs : 0<s) :
    let u := Nat.sqrt (n*s^2/N)
    Real.sqrt ((n:ℝ)/N) ∈ Set.Icc ((u:ℝ)/s) (((u+1:ℕ):ℝ)/s) := by
  let u := Nat.sqrt (n*s^2/N)
  have low : u^2*N ≤ n*s^2 := (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le' _)
  have top : n*s^2 < (u+1)^2*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt' _)
  have hl : (u:ℝ)^2*N ≤ (n:ℝ)*s^2 := by exact_mod_cast low
  have hh : (n:ℝ)*s^2 < ((u:ℝ)+1)^2*N := by exact_mod_cast top
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have hS : 0<(s:ℝ) := by exact_mod_cast hs
  have x := Real.sq_sqrt (by positivity : 0≤(n:ℝ)/N)
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [x,div_pow]
    exact (div_le_div_iff₀ (sq_pos_of_pos hS) hN).mpr hl
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [x,div_pow,Nat.cast_add,Nat.cast_one]
    exact (div_le_div_iff₀ hN (sq_pos_of_pos hS)).mpr hh.le

/-- A pair of distinct prime divisors certifies that a skipped atom has
zero von Mangoldt weight. -/
theorem mangoldt_zero_of_distinct_factors {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hdp : p∣n) (hdq : q∣n) : vonMangoldt n=0 := by
  apply vonMangoldt_eq_zero_iff.mpr
  intro h
  obtain ⟨r,hr,unique⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  exact hne ((unique p ⟨hp,hdp⟩).trans (unique q ⟨hq,hdq⟩).symm)

end BandCollapse
