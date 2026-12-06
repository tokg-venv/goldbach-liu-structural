import HexagonRowSum
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # A positive row at every sufficiently large primorial cutoff -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace BandCollapse

/-- A normalized smooth nonnegative window strictly inside (1,2) with a
global Lipschitz constant and bounded first derivative. -/
theorem hexagon_smooth_sieve_window :
    ∃ v : ℝ→ℝ, ∃ C D : ℝ, 0<C ∧ 0<D ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
    (∀ x, 0≤v x ∧ |v x|≤C ∧ |deriv v x|≤D) ∧ (∀ x, x∉Ioo (1:ℝ) 2 → v x=0) ∧
    (∫ x in (1:ℝ)..2, v x)=1 ∧ ∀ x y, |v x-v y|≤D*|x-y| := by
  let b : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let v := b.normed (volume : Measure ℝ)
  have sm : ContDiff ℝ (⊤ : ℕ∞) v := b.contDiff_normed
  have cs : HasCompactSupport v := b.hasCompactSupport_normed
  obtain ⟨A,cap⟩ := sm.continuous.bounded_above_of_compact_support cs
  obtain ⟨B,dcap⟩ := (sm.continuous_deriv (by simp)).bounded_above_of_compact_support cs.deriv
  have supp : Function.support v ⊆ Ioo (1:ℝ) 2 := by
    rw [show Function.support v=Metric.ball (3/2:ℝ) b.rOut from b.support_normed_eq]
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq] at hx
    change |x-3/2|<1/4 at hx
    exact ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩
  refine ⟨v,max A 1,max B 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),
    lt_of_lt_of_le zero_lt_one (le_max_right ..),sm,?_,?_,?_,?_⟩
  · intro x
    exact ⟨div_nonneg (b.nonneg (x:=x)) (b.integral_pos (μ:=volume)).le,
      (cap x).trans (le_max_left ..),(dcap x).trans (le_max_left ..)⟩
  · exact fun x hx => Function.notMem_support.mp (fun h => hx (supp h))
  · rw [intervalIntegral.integral_eq_integral_of_support_subset (supp.trans Ioo_subset_Ioc_self)]
    exact b.integral_normed
  · intro x y
    have h := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => sm.differentiable (by simp) t) (fun t _ => dcap t) (Set.mem_univ y) (Set.mem_univ x)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))

/-- For a positive Buchstab difference, some actual even integer row has
unit bias of order H/log z at every sufficiently large cutoff. -/
theorem hexagon_large_positive_row {u : ℝ} (hu : 63<u) (drop : buchstab (u+1)<buchstab u) :
    ∃ v : ℝ→ℝ, ∃ C D c : ℝ, 0<C ∧ 0<D ∧ 0<c ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ x, 0≤v x ∧ |v x|≤C ∧ |deriv v x|≤D) ∧ (∀ x, x∉Ioo (1:ℝ) 2 → v x=0) ∧
      ∀ᶠ z : ℝ in atTop, ∃ a : ℕ, Even a ∧ (a:ℝ)≤2*z^(u+1) ∧
      c*z^u/Real.log z < hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*z^(u+1)⌋₊ a
        (fun x => v (x/z^(u+1))*v ((x-a)/z^u)) := by
  obtain ⟨v,C,D,cp,dp,smooth,cap,supp,mass,lip⟩ := hexagon_smooth_sieve_window
  have one := smooth.of_le (show (1:WithTop ℕ∞)≤(⊤ : ℕ∞) by simp)
  have mean := hexagon_sieve_total_limit hu v v one one supp supp mass mass cp dp (fun x => (cap x).2.1) lip
  let d := buchstab u-buchstab (u+1)
  have dpos : 0<d := sub_pos.mpr drop
  have lower := mean.eventually (lt_mem_nhds (show d/2<buchstab u-buchstab (u+1) by change d/2<d; linarith))
  refine ⟨v,C,D,d/8,cp,dp,by positivity,smooth,cap,supp,?_⟩
  filter_upwards [lower,eventually_gt_atTop (2:ℝ)] with z hz two
  let M := z^(u+1)
  let H := z^u
  have zp : 0<z := by linarith
  have M1 : 1≤M := Real.one_le_rpow (by linarith) (by linarith)
  have mp : 0<M := by linarith
  have hp : 0<H := Real.rpow_pos_of_pos zp _
  have lg := Real.log_pos (show 1<z by linarith)
  let S := (Finset.range (⌊2*M⌋₊+1)).filter Even
  let A := fun a : ℕ => hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*M⌋₊ a (fun x => v (x/M)*v ((x-a)/H))
  have card : (S.card:ℝ)≤3*M := by
    have raw : S.card≤⌊2*M⌋₊+1 := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    have cast : (S.card:ℝ)≤(⌊2*M⌋₊:ℝ)+1 := by exact_mod_cast raw
    linarith [Nat.floor_le (by positivity : 0≤2*M)]
  by_contra! no
  have all (a : ℕ) (ha : a∈S) : A a≤d/8*H/Real.log z := by
    obtain ⟨inR,ev⟩ := Finset.mem_filter.mp ha
    have bound : a≤⌊2*M⌋₊ := by have := Finset.mem_range.mp inR; omega
    exact no a ev ((Nat.le_floor_iff (by positivity : 0≤2*M)).mp bound)
  have sum : (∑ a ∈ S, A a) ≤ (3*M)*(d/8*H/Real.log z) := by
    exact (show (∑ a ∈ S, A a) ≤ (S.card:ℝ)*(d/8*H/Real.log z) by
      simpa using Finset.sum_le_card_nsmul _ _ _ all).trans (mul_le_mul_of_nonneg_right card (by positivity))
  change d/2<(∑ a∈S,A a)*Real.log z/(M*H) at hz
  have h := (lt_div_iff₀ (mul_pos mp hp)).mp hz
  have low := mul_le_mul_of_nonneg_right sum lg.le
  rw [show 3*M*(d/8*H/Real.log z)*Real.log z=3*M*(d/8*H) by field_simp] at low
  nlinarith [mul_pos (mul_pos dpos mp) hp]

end BandCollapse
