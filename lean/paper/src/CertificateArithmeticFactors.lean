import CertificateBlockChecker

/-! # Auditable factor witnesses for high-precision arithmetic rows -/

set_option autoImplicit false
namespace BandCollapse
open ArithmeticFunction

/-- Each 17-bit field supplies a prime factor below 4096 and its exponent.
A zero field proposes that n itself is prime (or n≤1). Every decoded result
must pass WeightWitness.valid before it can bound an arithmetic atom. -/
def codedWeight (bits k n : ℕ) : WeightWitness :=
  let code := (bits >>> (17*(k-1))) % (2^17)
  if code=0 then if n≤1 then ⟨1,0⟩ else ⟨n,1⟩ else
    let p := code/32
    let e := code%32
    if p^e=n then ⟨p,e⟩ else ⟨p^e,0⟩

/-- Verify both signed families of shifts, including every zero-weight entry. -/
def factorRowInterval (d : SectionSevenData) (m lp lm posBits negBits : ℕ) : Option (ℚ × ℚ) := do
  if ¬m.Coprime d.modulus then return (0,0)
  let a := windowWeightWitness m
  guard (a.valid m)
  if a.exponent=0 then return (0,0)
  let pos := fun k => m+k*d.modulus
  let neg := fun k => k*d.modulus-m
  let wp := fun k => codedWeight posBits k (pos k)
  let wn := fun k => codedWeight negBits k (neg k)
  guard (shiftWeightsValid pos wp lp && shiftWeightsValid neg wn lm)
  let p := shiftInterval d m a pos wp lp
  let n := shiftInterval d m a neg wn lm
  return ((p.1-n.2)/d.modulus,(p.2-n.1)/d.modulus)

theorem factorRowInterval_sound {d : SectionSevenData} (hN : 0<d.modulus)
    {m lp lm a b : ℕ} {v : ℚ × ℚ} (test : factorRowInterval d m lp lm a b = some v) :
    coprimeRow d m lp lm ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  by_cases hc : m.Coprime d.modulus
  · rw [coprimeRow,ite_eq_left hc]
    let w := windowWeightWitness m
    by_cases ok : w.valid m=true
    · by_cases zero : w.exponent=0
      · have h := weight_eq_log_base w m ok
        simp [WeightWitness.base,zero] at h
        have e : (0,0) = v := Option.some.inj (by simpa [factorRowInterval,hc,←show w=windowWeightWitness m from rfl,ok,zero] using test)
        subst v
        simp [packedArithmeticRow,packedArithmeticAtom,h]
      · let pos := fun k => m+k*d.modulus
        let neg := fun k => k*d.modulus-m
        let wp := fun k => codedWeight a k (pos k)
        let wn := fun k => codedWeight b k (neg k)
        let p := shiftInterval d m w pos wp lp
        let n := shiftInterval d m w neg wn lm
        have eq : (if shiftWeightsValid pos wp lp && shiftWeightsValid neg wn lm then
            some ((p.1-n.2)/d.modulus,(p.2-n.1)/d.modulus) else none) = some v := by
          simp only [factorRowInterval,ite_eq_right (not_not_intro hc),←show w=windowWeightWitness m from rfl,
            ok,zero,ite_true,ite_false,guard,pure_bind] at test
          by_cases hv : (shiftWeightsValid pos wp lp && shiftWeightsValid neg wn lm)=true <;>
            simpa [p,n,pos,neg,wp,wn,hv] using test
        split at eq
        next hv =>
          obtain ⟨pl,mi⟩ := Bool.and_eq_true_iff.mp hv
          obtain ⟨u,U⟩ := shiftInterval_sound d hN m w ok pos wp lp pl
          obtain ⟨v₀,V⟩ := shiftInterval_sound d hN m w ok neg wn lm mi
          obtain rfl := Option.some.inj eq
          simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
          exact ⟨div_le_div_of_nonneg_right (sub_le_sub u V) (Nat.cast_nonneg _),
            div_le_div_of_nonneg_right (sub_le_sub U v₀) (Nat.cast_nonneg _)⟩
        next => simp at eq
    · simp [factorRowInterval,hc,←show w=windowWeightWitness m from rfl,ok] at test
  · simp [factorRowInterval,hc] at test
    subst v
    simp [coprimeRow,hc]

/-- Each row receives one packed witness per direction. -/
def factorBlock (d : SectionSevenData) (lp lm start : ℕ) :
    List (ℕ × ℕ) → Option (ℚ × ℚ)
  | [] => some (0,0)
  | (a,b)::rest => do
    let v ← factorRowInterval d start lp lm a b
    let u ← factorBlock d lp lm (start+1) rest
    return (v.1+u.1,v.2+u.2)

theorem factorBlock_sound {d : SectionSevenData} (hN : 0<d.modulus) {lp lm start : ℕ}
    {rows : List (ℕ × ℕ)} {v : ℚ × ℚ} (test : factorBlock d lp lm start rows = some v) :
    (∑ i ∈ Finset.range rows.length, coprimeRow d (start+i) lp lm) ∈ Set.Icc (v.1:ℝ) (v.2:ℝ) := by
  induction rows generalizing start v with
  | nil => simp [factorBlock] at test; subst v; simp
  | cons row rest ih =>
    obtain ⟨a,b⟩ := row
    cases h : factorRowInterval d start lp lm a b with
    | none => simp [factorBlock,h] at test
    | some q =>
      cases g : factorBlock d lp lm (start+1) rest with
      | none => simp [factorBlock,h,g] at test
      | some u =>
        have eq : (q.1+u.1,q.2+u.2) = v := by simpa [factorBlock,h,g] using test
        subst v
        obtain ⟨l,r⟩ := factorRowInterval_sound hN h
        obtain ⟨L,R⟩ := ih g
        rw [List.length_cons,Finset.sum_range_succ']
        have eqSum : (∑ i ∈ Finset.range rest.length, coprimeRow d (start+(i+1)) lp lm) =
            ∑ i ∈ Finset.range rest.length, coprimeRow d (start+1+i) lp lm := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1; omega
        rw [eqSum,Nat.add_zero]
        simp only [Rat.cast_add,Set.mem_Icc]
        exact ⟨(add_le_add l L).trans_eq (add_comm _ _), (add_comm _ _).le.trans (add_le_add r R)⟩

end BandCollapse
