import CertificateAtomBounds
import Mathlib.Data.Nat.Prime.Factorial

/-! # Checked prime powers and skipped weights in the window sum -/
set_option autoImplicit false
namespace BandCollapse
open ArithmeticFunction

/-- A coprimality test against B! suffices below the next square. -/
private theorem prime_of_sieve {n B : ℕ} (hn : 1<n) (hb : n<(B+1)^2)
    (h : n.Coprime B.factorial) : n.Prime := by
  have hm := (Nat.coprime_factorial_iff (by omega : n≠1)).mp h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0<n) bad
  exact (not_le_of_gt hb) ((Nat.pow_le_pow_left (by omega : B+1≤n.minFac) 2).trans hsq)

/-- Generate an ordinary numeral. The equalities below verify each numeral
against the factorial definition in the kernel. -/
elab "factorial_numeral " n:num : term => do
  let mut result := 1
  for i in [:n.getNat] do result := result*(i+1)
  return Lean.mkRawNatLit result

private def fact31 := factorial_numeral 31
private def fact997 := factorial_numeral 997
private def fact3200 := factorial_numeral 3200
private theorem fact31_eq : fact31 = Nat.factorial 31 := by decide +kernel
private theorem fact997_eq : fact997 = Nat.factorial 997 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem fact3200_eq : fact3200 = Nat.factorial 3200 := by decide +kernel

/-- The three cutoffs cover every physical integer in the three archives. -/
def windowPrime (n : ℕ) : Bool :=
  if n ≤ 31 then decide n.Prime
  else if n < 32^2 then decide (n.Coprime fact31)
  else if n < 998^2 then decide (n.Coprime fact997)
  else decide (n < 3201^2 ∧ n.Coprime fact3200)

theorem windowPrime_sound {n : ℕ} (h : windowPrime n=true) : n.Prime := by
  unfold windowPrime at h
  split_ifs at h with h1 h2 h3
  · exact of_decide_eq_true h
  · exact prime_of_sieve (by omega) h2 (fact31_eq ▸ of_decide_eq_true h)
  · exact prime_of_sieve (by omega) h3 (fact997_eq ▸ of_decide_eq_true h)
  · obtain ⟨hb,hc⟩ := of_decide_eq_true h
    exact prime_of_sieve (by omega) hb (fact3200_eq ▸ hc)

structure WeightWitness where
  divisor : ℕ
  exponent : ℕ
deriving Inhabited

/-- At exponent zero the divisor splits a number into two coprime
nontrivial factors. Zero and one have weight zero as well. -/
def WeightWitness.valid (w : WeightWitness) (n : ℕ) : Bool :=
  if w.exponent=0 then
    decide (n≤1 ∨ (1<w.divisor ∧ 1<n/w.divisor ∧ w.divisor*(n/w.divisor)=n ∧
      w.divisor.Coprime (n/w.divisor)))
  else windowPrime w.divisor && decide (w.divisor^w.exponent=n)

def WeightWitness.base (w : WeightWitness) : ℕ := if w.exponent=0 then 1 else w.divisor

theorem weight_eq_log_base (w : WeightWitness) (n : ℕ) (h : w.valid n=true) :
    vonMangoldt n=Real.log w.base := by
  unfold WeightWitness.valid at h
  unfold WeightWitness.base
  split_ifs at h ⊢ with he
  · rw [Nat.cast_one,Real.log_one]
    rcases of_decide_eq_true h with small|⟨ha,hb,hab,hcop⟩
    · interval_cases n <;> simp
    · apply vonMangoldt_eq_zero_iff.mpr
      intro hpow
      obtain hleft|hright := (hcop.isPrimePow_dvd_mul hpow).mp (dvd_of_eq hab.symm)
      · have hle := Nat.le_of_dvd (by omega : 0<w.divisor) hleft
        nlinarith [Nat.mul_le_mul_left w.divisor (by omega : 2 ≤ n/w.divisor)]
      · have hle := Nat.le_of_dvd (by omega : 0<n/w.divisor) hright
        nlinarith [Nat.mul_le_mul_right (n/w.divisor) (by omega : 2 ≤ w.divisor)]
  · obtain ⟨hp,hn⟩ := Bool.and_eq_true_iff.mp h
    rw [← of_decide_eq_true hn,vonMangoldt_apply_pow he,vonMangoldt_apply_prime (windowPrime_sound hp)]

/-- Search for a divisor of an odd composite; the resulting witness is
checked separately, so neither this search nor its fuel is trusted. -/
private def oddDivisor (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, a => if n%a=0 then a else oddDivisor n fuel (a+2)

private def dividePower (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n,0)
  | fuel+1, n =>
    if n%p=0 then
      let (r,k) := dividePower p fuel (n/p)
      (r,k+1)
    else (n,0)

/-- Propose a factorization witness from the integer itself. -/
def windowWeightWitness (n : ℕ) : WeightWitness :=
  if n≤1 then ⟨1,0⟩ else if windowPrime n then ⟨n,1⟩ else
    let p := if n%2=0 then 2 else oddDivisor n (n.sqrt/2+1) 3
    let (r,k) := dividePower p (n.log2+1) n
    if r=1 then ⟨p,k⟩ else ⟨n/r,0⟩

end BandCollapse
