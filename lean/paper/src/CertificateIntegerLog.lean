import CertificateLog

/-! # Integer evaluation of the logarithm series for lattice weights -/
set_option autoImplicit false
namespace BandCollapse

private def hornerValue (t : ℚ) (j d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range d, (t^2)^i/(2*((j:ℚ)+i)+1)

private theorem hornerValue_step (t : ℚ) (j d : ℕ) :
    hornerValue t j (d+1) = 1/(2*(j:ℚ)+1)+t^2*hornerValue t (j+1) d := by
  unfold hornerValue
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.cast_succ,Nat.cast_zero,add_zero,pow_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ']
  ring

private theorem lower_eq_horner (t : ℚ) (d : ℕ) :
    logSeriesLower t d = 2*t*hornerValue t 0 d := by
  unfold logSeriesLower hornerValue
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ',pow_mul]
  push_cast
  ring

/-- All accumulators share a fixed positive denominator. Each step rounds
down twice. The ratio t²≤1/9 bounds the cumulative loss uniformly in d. -/
def logHornerInteger (u v scale : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, d+1 => scale/(2*j+1) + (u^2*logHornerInteger u v scale (j+1) d)/v^2

private theorem nat_floor_bounds (a b : ℕ) (hb : 0<b) :
    (a/b:ℕ) ≤ (a:ℚ)/b ∧ (a:ℚ)/b ≤ (a/b:ℕ)+1 := by
  have h : 0<(b:ℚ) := by exact_mod_cast hb
  constructor
  · exact (le_div_iff₀ h).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  · have bound := (Nat.lt_mul_div_succ a hb).le
    rw [Nat.mul_comm b] at bound
    exact (div_le_iff₀ h).mpr (by exact_mod_cast bound)

private theorem logHornerInteger_spec (u v scale j d : ℕ) (hv : 0<v) (hu : 3*u≤v) :
    let t := (u:ℚ)/v
    let z : ℚ := logHornerInteger u v scale j d
    z ≤ scale*hornerValue t j d ∧ scale*hornerValue t j d ≤ z+3 := by
  have vpos : (0:ℚ)<v := by exact_mod_cast hv
  have tpos : 0 ≤ (u:ℚ)/v := by positivity
  have h3 : (3:ℚ)*u≤v := by exact_mod_cast hu
  have tbound : (u:ℚ)/v ≤ 1/3 := (div_le_iff₀ vpos).mpr (by linarith)
  have termsq : ((u:ℚ)/v)^2 ≤ 1/9 := by nlinarith [mul_nonneg (sub_nonneg.mpr tbound) (by positivity : 0≤1/3+(u:ℚ)/v)]
  induction d generalizing j with
  | zero => simp [logHornerInteger,hornerValue]
  | succ d ih =>
    have ih' := ih (j+1)
    let prev := logHornerInteger u v scale (j+1) d
    let t := (u:ℚ)/v
    have hh (z : ℚ) : ((u:ℚ)^2*z)/(v:ℚ)^2=t^2*z := by dsimp [t]; ring
    have hA := nat_floor_bounds scale (2*j+1) (by omega)
    have hB := nat_floor_bounds (u^2*prev) (v^2) (pow_pos hv _)
    push_cast at hA hB
    rw [hh] at hB
    have pos : 0≤t^2 := sq_nonneg _
    have lo := mul_le_mul_of_nonneg_left ih'.1 pos
    have hi := mul_le_mul_of_nonneg_left ih'.2 pos
    simp only [logHornerInteger,Nat.cast_add,hornerValue_step]
    change (↑(scale/(2*j+1)):ℚ) + ↑(u^2*prev/v^2) ≤ _ ∧ _ ≤ (↑(scale/(2*j+1)):ℚ) + ↑(u^2*prev/v^2)+3
    change t^2*(prev:ℚ) ≤ _ at lo
    change _ ≤ t^2*((prev:ℚ)+3) at hi
    change t^2 ≤ 1/9 at termsq
    have e : (scale:ℚ)*(1/(2*(j:ℚ)+1)+t^2*hornerValue t (j+1) d) =
        scale/(2*(j:ℚ)+1)+t^2*((scale:ℚ)*hornerValue t (j+1) d) := by ring
    change t^2*(prev:ℚ) ≤ t^2*(scale*hornerValue t (j+1) d) at lo
    change t^2*(scale*hornerValue t (j+1) d) ≤ t^2*((prev:ℚ)+3) at hi
    rw [e]
    constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,lo,hi,termsq]

/-- Fixed-scale bounds for the reduced logarithm. The final term on the
right bounds the series tail uniformly over 0 ≤ u/v ≤ 1/3. -/
def reducedLogBand (u v scale d : ℕ) : ℚ × ℚ :=
  let base : ℚ := 2*(u:ℚ)/v*logHornerInteger u v scale 0 d/scale
  (base,base+2/(scale:ℚ)+(1/3:ℚ)^(2*d))

theorem reducedLogBand_encloses (u v scale d : ℕ) (hv : 0<v) (hu : 3*u≤v) (hs : 0<scale) :
    (reducedLogBand u v scale d).1 ≤ logSeriesLower ((u:ℚ)/v) d ∧
    logSeriesUpper ((u:ℚ)/v) d ≤ (reducedLogBand u v scale d).2 := by
  let t := (u:ℚ)/v
  let a : ℚ := logHornerInteger u v scale 0 d
  have vpos : 0<(v:ℚ) := by exact_mod_cast hv
  have spos : 0<(scale:ℚ) := by exact_mod_cast hs
  have h3 : 3*(u:ℚ)≤v := by exact_mod_cast hu
  have ht : 0≤t := by dsimp [t]; positivity
  have ht3 : t≤1/3 := (div_le_iff₀ vpos).mpr (by linarith)
  have den : 0<1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht3) (by positivity : 0≤1/3+t)]
  have powh := pow_le_pow_left₀ ht ht3 (2*d+1)
  rw [pow_succ (1/3:ℚ)] at powh
  have pw : 0≤(1/3:ℚ)^(2*d) := by positivity
  have du : 2*(t^(2*d+1)/(1-t^2)) ≤ (1/3:ℚ)^(2*d) := by
    rw [mul_div_assoc',div_le_iff₀ den]
    have ds : (2/3:ℚ)≤1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht3) (by positivity : 0≤1/3+t)]
    have hh := mul_le_mul_of_nonneg_left ds pw
    nlinarith only [powh,hh]
  have state := logHornerInteger_spec u v scale 0 d hv hu
  change a ≤ scale*hornerValue t 0 d ∧ scale*hornerValue t 0 d ≤ a+3 at state
  have lo := mul_le_mul_of_nonneg_left state.1 (show 0≤2*t by positivity)
  have hi := mul_le_mul_of_nonneg_left state.2 (show 0≤2*t by positivity)
  let base := 2*t*a/scale
  have Hlo : base ≤ logSeriesLower t d := by
    rw [lower_eq_horner]
    exact (div_le_iff₀ spos).mpr (by linarith only [lo])
  have Hhi : logSeriesLower t d ≤ base+2/scale := by
    rw [lower_eq_horner]
    change 2*t*hornerValue t 0 d ≤ 2*t*a/scale + 2/scale
    rw [← add_div,le_div_iff₀ spos]
    linarith only [hi,ht3]
  have he : 2*(u:ℚ)/v=2*t := by dsimp [t]; ring
  unfold reducedLogBand
  rw [he]
  exact ⟨Hlo,add_le_add Hhi du⟩

/-- Enclose the two exact rational endpoints used by the dyadically
scaled real-logarithm theorem. -/
theorem reducedLogBand_scaled (n k d scale : ℕ) (lo : 2^k≤n) (hi : n≤2*2^k) (hs : 0<scale) :
    let t := (((n:ℚ)/2^k)-1)/(((n:ℚ)/2^k)+1)
    let a := reducedLogBand 1 3 scale d
    let b := reducedLogBand (n-2^k) (n+2^k) scale d
    k*a.1+b.1 ≤ k*logSeriesLower (1/3) d+logSeriesLower t d ∧
      k*logSeriesUpper (1/3) d+logSeriesUpper t d ≤ k*a.2+b.2 := by
  have aa := reducedLogBand_encloses 1 3 scale d (by decide) (by decide) hs
  have pos : 0<2^k := Nat.two_pow_pos k
  have bb := reducedLogBand_encloses (n-2^k) (n+2^k) scale d (by omega) (by omega) hs
  dsimp only
  have den : (0:ℚ)<n+2^k := by positivity
  have de : (0:ℚ)<(n:ℚ)/2^k+1 := by positivity
  have e : (((n:ℚ)/2^k)-1)/(((n:ℚ)/2^k)+1) = (((n-2^k:ℕ):ℚ)/((n+2^k:ℕ):ℚ)) := by
    rw [Nat.cast_sub lo]
    push_cast
    field_simp
  rw [e]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left aa.1 (Nat.cast_nonneg k)) bb.1,
    add_le_add (mul_le_mul_of_nonneg_left aa.2 (Nat.cast_nonneg k)) bb.2⟩

end BandCollapse
