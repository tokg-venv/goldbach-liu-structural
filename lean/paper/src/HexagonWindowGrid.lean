import HexagonSieveRows
import Mathlib.NumberTheory.Chebyshev

/-! # Finite windows for the two Hexagon sieve sums -/
set_option autoImplicit false
noncomputable section
open Set Finset
namespace BandCollapse

/-- The negative row in the finite sieve identity equals the translated
short-interval sum, including the parity condition and natural subtractions. -/
theorem hexagon_grid_to_moving_interval {M H : ℝ} (mp : 0<M) (hp : 0<H)
    (w v : ℝ→ℝ) (ws : ∀ x, 2<x → w x=0) (vs : ∀ x, x∉Ioo (1:ℝ) 2 → v x=0) (t : ℕ) :
    let a := ((t:ℝ)+H)/2
    let b := ((t:ℝ)+2*H)/2
    (∑ n ∈ (Finset.Icc 1 ⌊2*M⌋₊).filter Odd, ConditionalGoldbach.mangoldt n*
        w (n/M)*v (((2*n-t:ℕ):ℝ)/H)) =
    ∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Odd,
        w (n/M)*v (1+((n:ℝ)-a)/(b-a))*ArithmeticFunction.vonMangoldt n := by
  classical
  intro a b
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have arg (n : ℕ) : 1+((n:ℝ)-a)/(b-a)=(2*n-t)/H := by
    dsimp [a,b]; field_simp; ring
  have val (n : ℕ) : v (((2*n-t:ℕ):ℝ)/H) = v ((2*n-t)/H) := by
    by_cases st : t≤2*n
    · push_cast [Nat.cast_sub st]; rfl
    · have natle : 2*n≤t := by omega
      have rle : 2*(n:ℝ)≤(t:ℝ) := by exact_mod_cast natle
      have neg : (2*(n:ℝ)-t)/H≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr rle) hp.le
      rw [Nat.sub_eq_zero_of_le (by omega : 2*n≤t)]
      simp only [Nat.cast_zero,zero_div]
      rw [vs 0 (by norm_num), vs _ (by intro h; linarith [h.1])]
  let f := fun n : ℕ => w (n/M)*v ((2*n-t)/H)*ArithmeticFunction.vonMangoldt n
  have hleft (n : ℕ) : ConditionalGoldbach.mangoldt n*w (n/M)*v (((2*n-t:ℕ):ℝ)/H)= f n := by
    rw [val]; dsimp [ConditionalGoldbach.mangoldt,f]; ring
  simp_rw [hleft,arg]
  apply Finset.sum_congr_of_eq_on_inter (f:=f) (g:=f)
  · intro n hn hn'
    obtain ⟨hi,odd⟩ := Finset.mem_filter.mp hn
    have no : n∉Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := fun h => hn' (Finset.mem_filter.mpr ⟨h,odd⟩)
    have out : (2*(n:ℝ)-t)/H∉Ioo (1:ℝ) 2 := by
      intro inside
      have lo : a<(n:ℝ) := by dsimp [a]; linarith [(lt_div_iff₀ hp).mp inside.1]
      have up : (n:ℝ)≤b := by dsimp [b]; linarith [(div_lt_iff₀ hp).mp inside.2]
      exact no (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt ap.le).mpr lo,(Nat.le_floor_iff bp.le).mpr up⟩)
    simp [f,vs _ out]
  · intro n hn hn'
    obtain ⟨hi,odd⟩ := Finset.mem_filter.mp hn
    have np : 1≤n := by have := (Finset.mem_Ioc.mp hi).1; omega
    have no : ⌊2*M⌋₊<n := by
      by_contra! h
      exact hn' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨np,h⟩,odd⟩)
    have lr := (Nat.floor_lt (by positivity : 0≤2*M)).mp no
    simp [f,ws _ ((lt_div_iff₀ mp).mpr lr)]

  · intros; rfl

end BandCollapse
