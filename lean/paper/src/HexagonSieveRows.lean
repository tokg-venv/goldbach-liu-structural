import HexagonProgression

/-! # The two exact row reindexings for the Hexagon primorial sieve -/
set_option autoImplicit false
noncomputable section
open Finset ConditionalGoldbach
namespace BandCollapse

private theorem sieve_parity {q x m a : ℕ} (eq : Even q) (cp : x.Coprime q)
    (rel : (a+x)%2=m%2) : Even a ↔ Odd m := by
  have xo := Nat.odd_iff.mp ((Nat.Coprime.of_dvd_right eq.two_dvd cp).odd_of_right)
  rw [Nat.even_iff,Nat.odd_iff]
  omega

private theorem reflect_sieve_sum {L m U : ℕ} (lo : L ≤ m) (hi : m ≤ U)
    (g : ℕ→ℝ) (zero : g 0=0) (endp : ∀ h, L < h → g h=0) :
    ∑ a ∈ range (U+1), g (m-a) = ∑ h ∈ range (L+1), g h := by
  have r : range (m+1) ⊆ range (U+1) := range_mono (by omega)
  have e : range (L+1) ⊆ range (m+1) := range_mono (by omega)
  calc
    _ = ∑ a ∈ range (m+1), g (m-a) := (sum_subset r (by
      intro a _ extra
      rw [mem_range,not_lt] at extra
      simpa only [Nat.sub_eq_zero_of_le (by omega : m ≤ a)] using zero)).symm
    _ = ∑ a ∈ range (m+1), g a := by simpa using sum_range_reflect g (m+1)
    _ = _ := (sum_subset e (by
      intro a _ extra; apply endp; rw [mem_range,not_lt] at extra; omega)).symm

private theorem translate_sieve_sum {L m U : ℕ} (lo : L ≤ m) (hi : m ≤ U)
    (v g : ℕ→ℝ) (zero : v 0=0) (endp : ∀ h, L ≤ h → v h=0) :
    ∑ a ∈ range (U+1), v (m-a)*g (a+m) =
      ∑ t ∈ range (2*U+1), v (2*m-t)*g t := by
  apply sum_bij_ne_zero (fun a _ _ => a+m)
  · intro a ha _; rw [mem_range] at *; omega
  · intro a _ _ b _ _ e; omega
  · intro t ht nz
    have tm : m<t := by
      by_contra! e
      have := endp (2*m-t) (by omega)
      simp [this] at nz
    have t2 : t<2*m := by
      by_contra! e
      simp [Nat.sub_eq_zero_of_le e,zero] at nz
    refine ⟨t-m,mem_range.mpr (by omega),?_,by omega⟩
    rwa [show m-(t-m)=2*m-t by omega,show t-m+m=t by omega]
  · intro a _ _
    rw [show 2*m-(a+m)=m-a by omega]

/-- Summing the actual progression main term over all even row indices
separates the positive term into two factors. The negative term is a moving
short interval indexed by the coprime values of a+m. -/
theorem hexagon_sieve_row_identity {q L U : ℕ} (eq : Even q)
    (w v : ℕ→ℝ) (B : ℕ→ℝ→ℝ) (grid : ∀ a m : ℕ, B a m=w m*v (m-a))
    (low : ∀ m, m<L → w m=0) (v0 : v 0=0) (high : ∀ h, L ≤ h → v h=0) :
    (∑ a ∈ (range (U+1)).filter Even, hexagonUnitBias q U a (B a)) =
    (∑ m ∈ (Icc 1 U).filter Odd, mangoldt m*w m) *
      (∑ h ∈ (range (L+1)).filter (fun h => h.Coprime q), v h) -
    ∑ t ∈ (range (2*U+1)).filter (fun t => t.Coprime q),
      ∑ m ∈ (Icc 1 U).filter Odd, mangoldt m*w m*v (2*m-t) := by
  classical
  let c := fun m => mangoldt m*w m
  let unit := fun x : ℕ => if x.Coprime q then (1:ℝ) else 0
  let p := fun h => v h*unit h
  have each (a m : ℕ) : (if Even a then mangoldt m*B a m*
      ((if IsUnit ((a:ZMod q)-m) then (1:ℝ) else 0) - if IsUnit ((a:ZMod q)+m) then 1 else 0) else 0) =
      if Odd m then c m*(p (m-a)-v (m-a)*unit (a+m)) else 0 := by
    rw [grid]
    by_cases le : a ≤ m
    · have sub : IsUnit ((a:ZMod q)-m) ↔ (m-a).Coprime q := by
        rw [← ZMod.isUnit_iff_coprime,Nat.cast_sub le]
        constructor <;> intro h <;> simpa only [neg_sub] using h.neg
      have add : IsUnit ((a:ZMod q)+m) ↔ (a+m).Coprime q := by rw [← ZMod.isUnit_iff_coprime,Nat.cast_add]
      simp only [sub,add]
      have ms (cp : (m-a).Coprime q) := sieve_parity (a:=a) (m:=m) eq cp (by omega)
      have pl (cp : (a+m).Coprime q) := sieve_parity (a:=a) (m:=m) eq cp (by omega)
      simp only [c,p,unit]
      by_cases l : (m-a).Coprime q <;> by_cases r : (a+m).Coprime q <;>
        by_cases e : Even a <;> by_cases o : Odd m <;>
        simp only [l,r,e,o,↓reduceIte,mul_zero,sub_zero,sub_self,zero_sub] <;>
        first | (exfalso; solve_by_elim [Iff.mp, Iff.mpr]) | ring
    · have h : m-a=0 := by omega
      simp [h,v0,c,p]
  have one (m : ℕ) (hm : m∈Icc 1 U) :
      (∑ a ∈ range (U+1), if Odd m then c m*(p (m-a)-v (m-a)*unit (a+m)) else 0) =
      (if Odd m then c m else 0)*(∑ h ∈ range (L+1), p h) -
      ∑ t ∈ range (2*U+1), (if Odd m then c m*v (2*m-t) else 0)*unit t := by
    by_cases odd : Odd m
    · simp only [odd,↓reduceIte]
      by_cases lm : L ≤ m
      · simp_rw [mul_assoc (c m) (v _) (unit _)]
        rw [← mul_sum,← mul_sum,← mul_sub]
        rw [sum_sub_distrib,reflect_sieve_sum lm (mem_Icc.mp hm).2 p
          (by simp [p,v0]) (fun h hh => by simp [p,high h hh.le]),
          translate_sieve_sum lm (mem_Icc.mp hm).2 v unit v0 high]
      · simp [c,low m (by omega)]
    · simp [odd]
  simp only [sum_filter] at *
  unfold hexagonUnitBias
  simp_rw [ite_sum_zero,each]
  rw [sum_comm]
  rw [Finset.sum_congr rfl one]
  rw [sum_sub_distrib,← sum_mul,sum_comm (s:=Icc 1 U) (t:=range (2*U+1))]
  congr 1
  · simp [p,unit,c,apply_ite]
  · apply sum_congr rfl
    intro t _
    rw [← sum_mul]
    by_cases cp : t.Coprime q <;> simp [unit,cp,c]

end BandCollapse
