import CertificateWeightInterpolation

/-! # Random access to enclosures of geometric weight knots -/
set_option autoImplicit false
namespace BandCollapse

/-- Enclose the coordinate and its two reciprocal powers by squaring.
At most one square and one product are needed per index bit. -/
def weightPowerBits (S : ℕ) (step : WeightKnotState) : ℕ → ℕ → WeightKnotState
  | 0, _ => ⟨⟨S,S⟩,⟨S,S⟩,⟨S,S⟩⟩
  | b+1,k =>
    let v := weightPowerBits S step b (k/2)
    let square := v.advance S v
    if k%2=0 then square else square.advance S step

theorem weightPowerBits_covers {S : ℕ} {step : WeightKnotState} {p q r : ℝ}
    (hs : 0<S) (hr : 0<r) (hc : step.Covers S p q r) (b k : ℕ) (hk : k<2^b) :
    (weightPowerBits S step b k).Covers S p q (r^k) := by
  induction b generalizing k with
  | zero =>
    have h : k=0 := by simpa using hk
    subst k
    have nz : (S:ℝ)≠0 := by exact_mod_cast hs.ne'
    simp [weightPowerBits,WeightKnotState.Covers,WeightKnotBand.Covers,nz]
  | succ b ih =>
    rw [pow_succ] at hk
    have half := ih (k/2) (by omega)
    have pos := pow_pos hr (k/2)
    have sq := weightKnotState_covers_advance hs pos pos half half
    unfold weightPowerBits
    split_ifs with even
    · rwa [←pow_add,show k/2+k/2=k by omega] at sq
    · have odd := weightKnotState_covers_advance hs (mul_pos pos pos) hr sq hc
      rwa [←pow_add,←pow_succ,show k/2+k/2+1=k by omega] at odd

def indexedWeightState (base : WeightKnotBand) (i : ℕ) : WeightKnotState :=
  let S := 2^96
  (windowWeightStart S base).advance S (weightPowerBits S (windowWeightStep S base) (i.log2+1) i)

theorem indexedWeightNode {p : ℝ} {base : WeightKnotBand}
    (hp : p ∈ Set.Icc 0 1) (hl : 0<base.lo) (hc : base.Covers (2^96) ((2:ℝ)^p))
    (i : ℕ) (hx : 0<(indexedWeightState base i).x.lo)
    (hd : 0<(indexedWeightState base i).a.lo+(indexedWeightState base i).b.lo) :
    ((indexedWeightState base i).node (2^96)).Covers (2^96)
      (geometricWeight p (1/4) (((indexedWeightState base i).x.hi:ℝ)/(2^96:ℕ))) := by
  have rs : 0<weightRealStep 2 14 := Real.rpow_pos_of_pos (by norm_num) _
  have hc' := weightPowerBits_covers (by decide : 0<2^96) rs (windowWeightStep_covers hl hc)
    (i.log2+1) i (Nat.lt_log2_self)
  exact weightKnotState_covers_node (by decide) hp (by constructor <;> norm_num)
    (weightKnotState_covers_advance (by decide) (by norm_num : (0:ℝ)<1/16) (pow_pos rs i)
      (windowWeightStart_covers hc) hc') hx hd

end BandCollapse
