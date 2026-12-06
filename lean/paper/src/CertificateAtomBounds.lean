import CertificateWindowArithmetic
import CertificateIntegerLog

/-! # Certified enclosures for the logarithms and square roots of a lattice atom -/
set_option autoImplicit false
namespace BandCollapse
open ArithmeticFunction

def primeLogBand (n k d : ℕ) : ℚ × ℚ :=
  let raw := if n≤2*2^k then
      let two := reducedLogBand 1 3 (10^16) d
      let v := reducedLogBand (n-2^k) (n+2^k) (10^16) d
      (k*two.1+v.1,k*two.2+v.2)
    else
      let v := (n:ℚ)/2^k
      let t := (v-1)/(v+1)
      (k*logSeriesLower (1/3) d+logSeriesLower t d,k*logSeriesUpper (1/3) d+logSeriesUpper t d)
  (max 0 raw.1,raw.2)

private theorem primeLogBand_spec {n k : ℕ} (h : 2^k ≤ n) (d : ℕ) :
    Real.log (n:ℝ) ∈ Set.Icc ((primeLogBand n k d).1:ℝ) ((primeLogBand n k d).2:ℝ) := by
  obtain ⟨hl,hu⟩ := scaled_log_enclosure n k d h
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (one_le_pow₀ (by decide : 1≤(2:ℕ))).trans h
  unfold primeLogBand
  split_ifs with hhi
  · obtain ⟨lower,upper⟩ := reducedLogBand_scaled n k d (10^16) h hhi (by decide)
    exact ⟨by rw [Rat.cast_max,Rat.cast_zero]; exact max_le (Real.log_nonneg h1) ((Rat.cast_le.mpr lower).trans hl),
      hu.trans (Rat.cast_le.mpr upper)⟩
  · exact ⟨by rw [Rat.cast_max,Rat.cast_zero]; exact max_le (Real.log_nonneg h1) hl,hu⟩

/-- Signed rational interval for an atom. The two supplied bases have
logarithms equal to the respective von Mangoldt weights. -/
def latticeAtomBand (data : SectionSevenData) (m n p q k j depth scale : ℕ) : ℚ × ℚ :=
  let a := primeLogBand p k depth
  let b := primeLogBand q j depth
  let u := Nat.sqrt (n*scale^2/data.modulus)
  let c := packedAtomCoefficient data m n
  let lo := a.1*b.1*((u:ℚ)/scale)
  let hi := a.2*b.2*(((u+1:ℕ):ℚ)/scale)
  (min (c*lo) (c*hi), max (c*lo) (c*hi))

theorem latticeAtomBand_sound (data : SectionSevenData) (m n p q k j depth scale : ℕ)
    (hN : 0<data.modulus) (hs : 0<scale) (hp : 2^k ≤ p) (hq : 2^j ≤ q)
    (hm : vonMangoldt m=Real.log p) (hn : vonMangoldt n=Real.log q) :
    let band := latticeAtomBand data m n p q k j depth scale
    packedArithmeticAtom data m n ∈ Set.Icc (band.1:ℝ) (band.2:ℝ) := by
  let a := primeLogBand p k depth
  let b := primeLogBand q j depth
  let u := Nat.sqrt (n*scale^2/data.modulus)
  let c := packedAtomCoefficient data m n
  have ha := primeLogBand_spec hp depth
  have hb := primeLogBand_spec hq depth
  have hr := scaled_sqrt_ratio n data.modulus scale hN hs
  have ha0 : (0:ℝ) ≤ (a.1:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have hb0 : (0:ℝ) ≤ (b.1:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  let L := (a.1:ℝ)*b.1*((u:ℝ)/scale)
  let H := (a.2:ℝ)*b.2*(((u:ℝ)+1)/scale)
  let v := Real.log p*Real.log q*Real.sqrt ((n:ℝ)/data.modulus)
  have hle : L≤v := mul_le_mul (mul_le_mul ha.1 hb.1 hb0 (ha0.trans ha.1)) hr.1
    (by positivity) (mul_nonneg (ha0.trans ha.1) (hb0.trans hb.1))
  have hrU : Real.sqrt ((n:ℝ)/data.modulus) ≤ ((u:ℝ)+1)/scale := by simpa only [Nat.cast_add,Nat.cast_one] using hr.2
  have hhi : v≤H := mul_le_mul (mul_le_mul ha.2 hb.2 (hb0.trans hb.1) ((ha0.trans ha.1).trans ha.2)) hrU
    (Real.sqrt_nonneg _) (mul_nonneg ((ha0.trans ha.1).trans ha.2) ((hb0.trans hb.1).trans hb.2))
  have hats : packedArithmeticAtom data m n = (c:ℝ)*v := by unfold packedArithmeticAtom; rw [hm,hn]; dsimp [v,c]; ring
  dsimp only; rw [hats]
  unfold latticeAtomBand
  push_cast
  change min ((c:ℝ)*L) (c*H) ≤ (c:ℝ)*v ∧ (c:ℝ)*v ≤ max ((c:ℝ)*L) (c*H)
  rcases le_total 0 (c:ℝ) with hc|hc
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hle hc),
      (mul_le_mul_of_nonneg_left hhi hc).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hhi hc),
      (mul_le_mul_of_nonpos_left hle hc).trans (le_max_left ..)⟩

/-- Include the signed rational band in an outward-rounded numerical result. -/
theorem check_lattice_atom (data : SectionSevenData) (m n p q k j depth scale : ℕ) (lo hi : ℚ)
    (hN : 0<data.modulus) (hs : 0<scale) (hp : 2^k ≤ p) (hq : 2^j ≤ q)
    (hm : vonMangoldt m=Real.log p) (hn : vonMangoldt n=Real.log q)
    (check : let b := latticeAtomBand data m n p q k j depth scale; lo ≤ b.1 ∧ b.2 ≤ hi) :
    packedArithmeticAtom data m n ∈ Set.Icc (lo:ℝ) (hi:ℝ) :=
  let h := latticeAtomBand_sound data m n p q k j depth scale hN hs hp hq hm hn
  ⟨(Rat.cast_le.mpr check.1).trans h.1,h.2.trans (Rat.cast_le.mpr check.2)⟩

end BandCollapse
