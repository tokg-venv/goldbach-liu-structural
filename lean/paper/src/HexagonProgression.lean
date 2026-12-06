import HexagonCounting
import LiLiuSpectral
import ShiftMean

/-! # Progression averages for the actual Hexagon bias -/
set_option autoImplicit false
open ConditionalGoldbach GoldbachSpectral435 Finset
noncomputable section
namespace BandCollapse

/-- The two unit conditions in the progression average of the translated primes. -/
def hexagonUnitBias (q U : ℕ) (a : ZMod q) (B : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Icc 1 U, mangoldt m * B m *
    ((if IsUnit (a-m) then (1:ℝ) else 0) - if IsUnit (a+m) then 1 else 0)

/-- Summation at the actual operator moduli, smoothed inside the dyadic block. -/
def hexagonProgressionSum (q M : ℕ) (a : ZMod q) (B : ℝ → ℝ) : ℝ :=
  ∑ N ∈ range M, if (N:ZMod q)=a then broad (N/(M:ℝ)) * hexagonBias N B else 0

private theorem hexagon_sum_shifts {U M q : ℕ} (hM : 0<M) (hU : 4*U≤M)
    (a : ZMod q) (B : ℝ → ℝ) (supp : ∀ m : ℕ, U < m → B m = 0) :
    hexagonProgressionSum q M a B = ∑ m ∈ Icc 1 U, mangoldt m * B m *
      (shiftedMass q M m a false - shiftedMass q M m a true) := by
  classical
  let weight := fun m : ℕ => mangoldt m * B m
  let delta := fun N m : ℕ => mangoldt (N-m) - mangoldt (N+m)
  have extend (N : ℕ) (big : U<N) :
      hexagonBias N B = ∑ m ∈ Icc 1 U, if m.Coprime N then weight m * delta N m else 0 := by
    unfold hexagonBias
    rw [Finset.sum_filter]
    have sub : Icc 1 U ⊆ Icc 1 (N-1) := Finset.Icc_subset_Icc_right (by omega)
    exact (Finset.sum_subset sub (by
      intro m hm extra
      have beyond : U < m := by
        obtain ⟨lo,_⟩ := mem_Icc.mp hm
        by_contra! le
        exact extra (mem_Icc.mpr ⟨lo,le⟩)
      simp [supp m beyond])).symm
  unfold hexagonProgressionSum
  calc
    _ = ∑ N ∈ range M, ∑ m ∈ Icc 1 U, weight m * (if (N:ZMod q)=a ∧ m.Coprime N then
        delta N m * broad (N/(M:ℝ)) else 0) := by
      apply sum_congr rfl
      intro N _
      by_cases zero : broad (N/(M:ℝ))=0
      · simp [zero]
      have big : U<N := by
        by_contra! le
        exact zero (weight_zero_low M N hM (by omega))
      rw [extend N big]
      by_cases cls : (N:ZMod q)=a
      · simp only [cls,↓reduceIte,true_and,Finset.mul_sum]
        apply sum_congr rfl
        intro m _
        by_cases cp : m.Coprime N <;> simp [cp] <;> ring
      · simp [cls]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      unfold shiftedMass
      rw [← Finset.mul_sum,← Finset.sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro N _
      simp only [Bool.false_eq_true,↓reduceIte,delta]
      split_ifs <;> ring

/-- A single pair of constants works for all moduli, shifts and residue
classes. The error is multiplied by the total absolute weight of the window. -/
theorem hexagon_progression_average :
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ q : ℕ, ∀ [NeZero q], 4≤q →
      ∀ M U : ℕ, 0<M → 4*q≤M → 4*U≤M →
      ∀ a : ZMod q, ∀ B : ℝ → ℝ, (∀ m : ℕ, U < m → B m = 0) →
      |hexagonProgressionSum q M a B - (principalMass q M broad/q.totient) *
        hexagonUnitBias q U a B| ≤
        (2 * (Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2) + 2*Real.sqrt M*Real.log M +
          D*U*Real.log (2*M))) * ∑ m ∈ Icc 1 U, |mangoldt m * B m| := by
  classical
  obtain ⟨C,D,cpos,dpos,estimate⟩ := shifted_estimate
  refine ⟨C,D,cpos,dpos,?_⟩
  intro q _ hq M U hp hqM hUM a B supp
  let P := principalMass q M broad/q.totient
  let E := Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2) + 2*Real.sqrt M*Real.log M +
    D*U*Real.log (2*M)
  let unit := fun t : ZMod q => if IsUnit t then (1:ℝ) else 0
  have epLog : 0 ≤ Real.log ((2:ℝ)*M) := Real.log_nonneg (by exact_mod_cast (show 1≤2*M by omega))
  have err (m : ℕ) (hm : m ∈ Icc 1 U) (pos : Bool) :
      |shiftedMass q M m a pos - (if pos then unit (a+m) else unit (a-m))*P| ≤ E := by
    have H := estimate q hq (GoldbachSpectral435.Unconditional.local_GRH q) M m hp hqM
      (mem_Icc.mp hm).1 (by have := (mem_Icc.mp hm).2; omega) a pos
    have mU : (m:ℝ) ≤ U := by exact_mod_cast (mem_Icc.mp hm).2
    apply le_trans _ (show Real.sqrt M*(C*(M:ℝ)^(1/4:ℝ)*q^2) + 2*Real.sqrt M*Real.log M +
      D*m*Real.log (2*M) ≤ E by dsimp [E]; gcongr)
    cases pos <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;>
      simpa [unit,P,ite_mul] using H
  rw [hexagon_sum_shifts hp hUM a B supp]
  unfold hexagonUnitBias
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro m hm
  let L := shiftedMass q M m a false - unit (a-m)*P
  let R := shiftedMass q M m a true - unit (a+m)*P
  have id : mangoldt m * B m * (shiftedMass q M m a false - shiftedMass q M m a true) -
      P*(mangoldt m * B m * (unit (a-m)-unit (a+m))) = (mangoldt m*B m)*(L-R) := by
    dsimp [L,R]; ring
  have bound : |mangoldt m*B m*(L-R)| ≤ 2*E*|mangoldt m*B m| := by
    rw [abs_mul,mul_comm (2*E)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      |L-R| ≤ |L| + |R| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le L 0 R
      _ ≤ E+E := add_le_add (err m hm false) (err m hm true)
      _ = 2*E := (two_mul E).symm
  rw [← id] at bound
  by_cases left : IsUnit (a-m) <;> by_cases right : IsUnit (a+m) <;>
    simpa [unit,P,E,left,right] using bound

end BandCollapse
