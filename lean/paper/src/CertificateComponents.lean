import CertificateBlockChecker
import CertificateThresholds

/-! # The components and normalization of the archived Hardy quotient -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

def SectionSevenData.model (d : SectionSevenData) : ℝ :=
  let bf := (d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus
  let bg : ℝ := d.upperNodes.val d.upperNodes.lastIndex
  let f := fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u)
  let g := fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u
  modelSum d.modulus (⌈bf+bg⌉₊-1) (fun k => Jfun f g k)

def SectionSevenData.lowerEnergy (d : SectionSevenData) (α β : ℝ) : ℝ :=
  let a := (d.lowerNodes.val 0:ℝ)/d.modulus
  let f := fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u)
  (∫ u, rieszIntervalWeight d.modulus α β a u * (deriv (fun x => f x/Real.sqrt x) u)^2)/(2*Real.pi)

def SectionSevenData.upperEnergy (d : SectionSevenData) (α β : ℝ) : ℝ :=
  let a : ℝ := d.upperNodes.val 0
  let χ := packedInterpolant d.upperNodes d.upperValues
  (∫ u, rieszIntervalWeight d.modulus α β a u * (deriv χ u)^2)/(2*Real.pi)

/-- Both normalized energies are nonnegative on every admissible data set. -/
theorem packed_energies_nonneg {d : SectionSevenData} (hn : 0<d.modulus)
    (valid : d.admissible=true) (α β : ℝ) :
    0 ≤ d.lowerEnergy α β ∧ 0 ≤ d.upperEnergy α β := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at valid
  have hN : 0<(d.modulus:ℝ) := by exact_mod_cast hn
  have hl := valid.2.2.2.1
  have hf : (0:ℝ)<(d.lowerNodes.val 0:ℝ)/d.modulus := div_pos (by exact_mod_cast hl) hN
  have hx := (sampleVector_strictMono valid.1.1).monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
    (by simp [SampleVector.lastIndex]) (Nat.zero_le d.lowerNodes.lastIndex)
  have hg : 0<(d.upperNodes.val 0:ℝ) := by
    exact_mod_cast (div_pos (hl.trans_le hx) (by exact_mod_cast hn : 0<(d.modulus:ℚ))).trans valid.2.2.2.2.1
  constructor <;> apply div_nonneg _ (by positivity) <;> apply integral_nonneg <;> intro u
  · exact mul_nonneg (rieszIntervalWeight_pos hN hf α β u).le (sq_nonneg _)
  · exact mul_nonneg (rieszIntervalWeight_pos hN hg α β u).le (sq_nonneg _)

/-- The same factor 2π occurs in each normalized energy. -/
theorem packed_quotient_eq_components (d : SectionSevenData) (hn : 0<d.modulus)
    (valid : d.admissible=true) (α β : ℝ) :
    d.quotient α β =
      |d.arithmetic-d.model|/Real.sqrt (d.lowerEnergy α β*d.upperEnergy α β) := by
  let c := 2*Real.pi
  have hc : 0<c := by dsimp [c]; positivity
  let E := d.lowerEnergy α β
  let G := d.upperEnergy α β
  have nneg := packed_energies_nonneg hn valid α β
  have hraw :
      d.quotient α β = c*|d.arithmetic-d.model|/(Real.sqrt (G*c)*Real.sqrt (E*c)) := by
    dsimp [c,G,E,SectionSevenData.lowerEnergy,SectionSevenData.upperEnergy,SectionSevenData.quotient,
      sectionSevenQuotient,SectionSevenData.model,SectionSevenData.arithmetic]
    simp only [div_mul_cancel₀ _ (show 2*Real.pi≠0 by positivity)]
  rw [hraw,Real.sqrt_mul nneg.2,Real.sqrt_mul nneg.1,Real.sqrt_mul nneg.1]
  have hh := Real.mul_self_sqrt hc.le
  change c*|d.arithmetic-d.model|/(Real.sqrt G*Real.sqrt c*(Real.sqrt E*Real.sqrt c)) =
    |d.arithmetic-d.model|/(Real.sqrt E*Real.sqrt G)
  rw [show Real.sqrt G*Real.sqrt c*(Real.sqrt E*Real.sqrt c)=c*(Real.sqrt E*Real.sqrt G) by
    calc _ = (Real.sqrt c*Real.sqrt c)*(Real.sqrt E*Real.sqrt G) := by ring
         _ = _ := by rw [hh]]
  exact mul_div_mul_left _ _ hc.ne'

/-- Outward bounds on the arithmetic, model and two energies suffice
to compare this specific Hardy norm with the arithmetic threshold. -/
theorem packed_norm_gt_of_component_bounds {d : SectionSevenData} {N : ℕ} [NeZero N]
    (hN : 2<N) (he : d.modulus=N) (hlog : 8<Real.log (N:ℝ)) (valid : d.admissible=true)
    {A M F G D : ℝ} (ha : A≤d.arithmetic) (hm : d.model≤M)
    (hf : d.lowerEnergy (1/Real.log N) (1/8) ∈ Set.Ioc 0 F)
    (hg : d.upperEnergy (1/Real.log N) (1/8) ∈ Set.Ioc 0 G)
    (hd : deltaN N≤D) (hD : 0≤D)
    (num : D^2*(F*G)<(A-M)^2) (sign : M≤A) :
    deltaN N < sectionSevenOperatorNorm N hlog := by
  have hQ := packed_window_paper_quotient_le d he hN hlog valid
  rw [packed_quotient_eq_components d (he ▸ (by omega : 0<N)) valid] at hQ
  have hFG := mul_le_mul hf.2 hg.2 hg.1.le (hf.1.le.trans hf.2)
  have hs := Real.sqrt_le_sqrt hFG
  have hFG0 := mul_nonneg (hf.1.le.trans hf.2) (hg.1.le.trans hg.2)
  have sl : D*Real.sqrt (F*G)<A-M := by
    apply (sq_lt_sq₀ (mul_nonneg hD (Real.sqrt_nonneg _)) (sub_nonneg.mpr sign)).mp
    rwa [mul_pow,Real.sq_sqrt hFG0]
  apply lt_of_lt_of_le _ hQ
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hf.1 hg.1))).mpr
  calc deltaN N*_ ≤ D*_ := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
       _ ≤ D*Real.sqrt (F*G) := mul_le_mul_of_nonneg_left hs hD
       _ < A-M := sl
       _ ≤ d.arithmetic-d.model := sub_le_sub ha hm
       _ ≤ _ := le_abs_self _
end BandCollapse
