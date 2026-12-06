import HexagonProgression

/-! # Counting biased even moduli in each dyadic block -/
set_option autoImplicit false
noncomputable section
open Finset GoldbachSpectral435
namespace BandCollapse

/-- The actual progression in the dyadic block from the Hexagon statement. -/
def hexagonDyadicClass (X q a : ℕ) : Finset ℕ :=
  (Icc X (2*X)).filter (fun N => (N:ZMod q)=(a:ZMod q))

/-- A single residue class contains at most 2X/q+1 indices in [X,2X]. -/
theorem hexagon_dyadic_card (X q a : ℕ) :
    (hexagonDyadicClass X q a).card ≤ (2*X)/q+1 := by
  calc
    _ ≤ (range (2*X/q+1)).card := by
      apply Finset.card_le_card_of_injOn (fun N => N/q)
      · intro N hN
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hN).1).2))
      · intro m hm n hn h
        have mcls := (ZMod.natCast_eq_natCast_iff m a q).mp (mem_filter.mp hm).2
        have ncls := (ZMod.natCast_eq_natCast_iff n a q).mp (mem_filter.mp hn).2
        have mods : m%q=n%q := mcls.trans ncls.symm
        calc
          m = m%q+q*(m/q) := (Nat.mod_add_div m q).symm
          _ = n%q+q*(n/q) := by change m/q=n/q at h; rw [mods,h]
          _ = n := Nat.mod_add_div n q
    _ = _ := card_range _

/-- Evenness propagates from the chosen sieve row to every actual modulus. -/
theorem hexagon_dyadic_even {X q a N : ℕ} (eq : Even q) (ea : Even a)
    (h : N∈hexagonDyadicClass X q a) : Even N := by
  have r := (ZMod.natCast_eq_natCast_iff N a q).mp (mem_filter.mp h).2
  have t : N ≡ a [MOD 2] := r.of_dvd eq.two_dvd
  rw [Nat.even_iff] at *
  change N%2=a%2 at t
  exact t.trans ea

private theorem hexagon_progression_dyadic {X : ℕ} (xp : 0<X) (q a : ℕ) (B : ℝ→ℝ) :
    hexagonProgressionSum q (3*X) a B =
      ∑ N∈hexagonDyadicClass X q a, broad (N/((3*X:ℕ):ℝ))*hexagonBias N B := by
  unfold hexagonProgressionSum hexagonDyadicClass
  rw [← sum_filter]
  apply sum_congr_of_eq_on_inter
  · intro N hn no
    apply mul_eq_zero_of_left
    apply Function.notMem_support.mp
    intro ne
    have pos : 0<((3*X:ℕ):ℝ) := by positivity
    have win := broad_support ne
    have rlo := (lt_div_iff₀ pos).mp win.1
    have rhi := (div_lt_iff₀ pos).mp win.2
    push_cast at rlo rhi
    have nx : X≤N := by exact_mod_cast (show (X:ℝ)≤N by linarith)
    have n2x : N≤2*X := by exact_mod_cast (show (N:ℝ)≤2*X by linarith)
    exact no (mem_filter.mpr ⟨mem_Icc.mpr ⟨nx,n2x⟩,(mem_filter.mp hn).2⟩)
  · intro N hn no
    have h := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact (no (mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hn).2⟩)).elim
  · intros; rfl

/-- The genuine smoothed arithmetic progression average yields many
individual moduli above threshold, even after excluding proper prime powers. -/
theorem hexagon_dyadic_many {X q a U : ℕ} (xp : 0<X) (B : ℝ→ℝ) {threshold cap : ℝ}
    (nonneg : 0≤threshold) (pos : 0<cap)
    (bound : ∀ N∈hexagonDyadicClass X q a, hexagonBias N B ≤ cap) :
    (hexagonProgressionSum q (3*X) a B-((2*X)/q+1:ℕ)*threshold)/cap -
      (hexagonPowerExceptions X U).card ≤
      ((((hexagonDyadicClass X q a).filter (fun N => threshold<hexagonBias N B)) \ hexagonPowerExceptions X U).card:ℝ) := by
  classical
  let S := hexagonDyadicClass X q a
  let A := S.filter (fun N => threshold<hexagonBias N B)
  let E := hexagonPowerExceptions X U
  have weighted (N : ℕ) (hn : N∈S) : broad (N/((3*X:ℕ):ℝ))*hexagonBias N B ≤
      threshold + if threshold<hexagonBias N B then cap else 0 := by
    have p : 0≤broad (N/((3*X:ℕ):ℝ)) := broad.nonneg
    have one : broad (N/((3*X:ℕ):ℝ)) ≤ 1 := broad.le_one
    by_cases big : threshold<hexagonBias N B
    · simp only [big,↓reduceIte]
      have up := mul_le_of_le_one_left (nonneg.trans big.le) one
      linarith [bound N hn]
    · simp only [big,↓reduceIte,add_zero]
      by_cases low : 0≤hexagonBias N B
      · exact (mul_le_of_le_one_left low one).trans (le_of_not_gt big)
      · exact (mul_nonpos_of_nonneg_of_nonpos p (le_of_not_ge low)).trans nonneg
  have sum := Finset.sum_le_sum weighted
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at sum
  simp only [sum_const,nsmul_eq_mul] at sum
  have sc : (S.card:ℝ)≤(((2*X)/q+1:ℕ):ℝ) := by exact_mod_cast hexagon_dyadic_card X q a
  have exc : (A.card:ℝ)≤(A\E).card+(E.card:ℝ) := by exact_mod_cast Finset.card_le_card_sdiff_add_card (s:=A) (t:=E)
  rw [hexagon_progression_dyadic xp]
  change (_-_)/cap-(E.card:ℝ)≤((A\E).card:ℝ)
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ pos).mpr
  change _ ≤ (S.card:ℝ)*threshold+(A.card:ℝ)*cap at sum
  linarith [mul_le_mul_of_nonneg_right sc nonneg,mul_le_mul_of_nonneg_right exc pos.le]
end BandCollapse
