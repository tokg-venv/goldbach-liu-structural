import CertificateRoundedWeightKnots
import CertificateWeightPowers

/-! # Geometric weight grid for the three archived Section 7 windows -/
set_option autoImplicit false
namespace BandCollapse
open WeightKnotBand

private def expPartial (z : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, z^i/i.factorial

private theorem checked_exp_power {N S : ℕ} {v : WeightKnotBand}
    {l₂ h₂ lN hN : ℚ} (h2 : Real.log 2 ∈ Set.Icc (l₂:ℝ) (h₂:ℝ))
    (h : Real.log N ∈ Set.Icc (lN:ℝ) (hN:ℝ)) (hn : 0<lN) (hlo : 0≤l₂)
    (unit : 2*h₂/lN≤1)
    (low : (v.lo:ℚ)/S ≤ expPartial (2*l₂/hN) 32)
    (high : expPartial (2*h₂/lN) 32 + (2*h₂/lN)^32*33/(Nat.factorial 32*32:ℚ) ≤ (v.hi:ℚ)/S) :
    v.Covers S ((2:ℝ)^(2/Real.log N)) := by
  have npos : (0:ℝ)<lN := by exact_mod_cast hn
  have nn := npos.trans_le h.1
  have lpos : (0:ℝ)≤l₂ := by exact_mod_cast hlo
  have low' : (2:ℝ)*l₂/hN ≤ 2*Real.log 2/Real.log N :=
    div_le_div₀ (by positivity) (by linarith [h2.1]) nn h.2
  have high' : 2*Real.log 2/Real.log N ≤ (2:ℝ)*h₂/lN :=
    div_le_div₀ (by linarith [h2.1,h2.2]) (by linarith [h2.2]) npos h.1
  have bpos := nn.trans_le h.2
  have expL := Real.sum_le_exp_of_nonneg (show 0≤(2:ℝ)*l₂/hN by positivity) 32
  have expH := Real.exp_bound' (show 0≤(2:ℝ)*h₂/lN from div_nonneg (by linarith [h2.1,h2.2]) npos.le)
    (by exact_mod_cast unit) (n:=32) (by decide)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      show Real.log 2*(2/Real.log N)=2*Real.log 2/Real.log N by ring]
  have lo := Rat.cast_le (K:=ℝ) |>.mpr low
  have hi := Rat.cast_le (K:=ℝ) |>.mpr high
  dsimp only [expPartial] at lo hi
  push_cast at lo hi
  exact ⟨lo.trans (expL.trans (Real.exp_le_exp.mpr low')),
    (Real.exp_le_exp.mpr high').trans (expH.trans (by simpa only [Nat.cast_ofNat,show (32:ℝ)+1=33 by norm_num] using hi))⟩

private theorem logForWeight2 : Real.log 2 ∈ Set.Icc (((6931471805599453094172321214581765/10^34):ℚ):ℝ) (((6931471805599453094172321214581766/10^34):ℚ):ℝ) :=
  check_log_enclosure 2 1 40 (by decide) _ _ (by decide +kernel) (by decide +kernel)

private theorem logForWeight40022 : Real.log 40022 ∈ Set.Icc (((105971845819015088217383396287442915/10^34):ℚ):ℝ) (((105971845819015088217383396287442916/10^34):ℚ):ℝ) :=
  check_log_enclosure 40022 15 40 (by decide) _ _ (by decide +kernel) (by decide +kernel)

private theorem logForWeight90014 : Real.log 90014 ∈ Set.Icc (((114077204927704467827428862504604920/10^34):ℚ):ℝ) (((114077204927704467827428862504604921/10^34):ℚ):ℝ) :=
  check_log_enclosure 90014 16 40 (by decide) _ _ (by decide +kernel) (by decide +kernel)

private theorem logForWeight90026 : Real.log 90026 ∈ Set.Icc (((114078537964809307849559893372347209/10^34):ℚ):ℝ) (((114078537964809307849559893372347210/10^34):ℚ):ℝ) :=
  check_log_enclosure 90026 16 40 (by decide) _ _ (by decide +kernel) (by decide +kernel)

def weightBase40022 : WeightKnotBand := ⟨90301047049441399978313505381,90301047049441399978313505437⟩

theorem weightBase40022_covers : weightBase40022.Covers (2^96) ((2:ℝ)^(2/Real.log 40022)) :=
  checked_exp_power logForWeight2 logForWeight40022 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def weightBase90014 : WeightKnotBand := ⟨89465608782304548100975399198,89465608782304548100975399252⟩

theorem weightBase90014_covers : weightBase90014.Covers (2^96) ((2:ℝ)^(2/Real.log 90014)) :=
  checked_exp_power logForWeight2 logForWeight90014 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def weightBase90026 : WeightKnotBand := ⟨89465481739319482997498160109,89465481739319482997498160161⟩

theorem weightBase90026_covers : weightBase90026.Covers (2^96) ((2:ℝ)^(2/Real.log 90026)) :=
  checked_exp_power logForWeight2 logForWeight90026 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def weightRootSteps (S : ℕ) (v : WeightKnotBand) : ℕ → WeightKnotBand
  | 0 => v
  | k+1 => (weightRootSteps S v k).sqrt S

noncomputable def weightRealStep (x : ℝ) (k : ℕ) := x^((1:ℝ)/2^k)

theorem weightRootSteps_covers {S : ℕ} {v : WeightKnotBand} {x : ℝ}
    (hs : 0<S) (hx : 0<x) (hv : v.Covers S x) (k : ℕ) :
    (weightRootSteps S v k).Covers S (weightRealStep x k) := by
  induction k with
  | zero => simpa [weightRootSteps,weightRealStep] using hv
  | succ k ih =>
    have eq : weightRealStep x (k+1) = Real.sqrt (weightRealStep x k) := by
      unfold weightRealStep
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hx.le,pow_succ]
      congr 1
      ring
    rw [eq]
    exact weightKnotBand_covers_sqrt hs ih

def windowWeightStart (S : ℕ) (base : WeightKnotBand) : WeightKnotState :=
  let squared := mul S base base
  ⟨⟨S/16,S/16⟩,mul S squared squared,⟨2*S,2*S⟩⟩

def windowWeightStep (S : ℕ) (base : WeightKnotBand) : WeightKnotState :=
  let x := weightRootSteps S ⟨2*S,2*S⟩ 14
  let a := weightRootSteps S (base.recip S) 14
  ⟨x,a,((x.sqrt S).sqrt S).recip S⟩

private theorem twoBand_covers {S : ℕ} (hs : 0<S) :
    (⟨2*S,2*S⟩ : WeightKnotBand).Covers S 2 := by
  have s : (S:ℝ)≠0 := by exact_mod_cast hs.ne'
  change _ ∈ Set.Icc _ _
  simp [Nat.cast_mul,mul_div_cancel_right₀ _ s]

theorem windowWeightStart_covers {p : ℝ} {base : WeightKnotBand}
    (h : base.Covers (2^96) ((2:ℝ)^p)) :
    (windowWeightStart (2^96) base).Covers (2^96) p (1/4) (1/16) := by
  have sq := weightKnotBand_covers_mul (by decide : 0<2^96) h h
  have fourth := weightKnotBand_covers_mul (by decide : 0<2^96) sq sq
  have power (e : ℝ) : ((1:ℝ)/16)^(-e)=(2:ℝ)^(4*e) := by
    rw [show (1:ℝ)/16=(2:ℝ)^(-(4:ℝ)) by norm_num,←Real.rpow_mul (by norm_num)]
    congr 1
    ring
  refine ⟨by norm_num [windowWeightStart,Covers],?_,?_⟩
  · rw [power,show (4:ℝ)*p=p*4 by ring,show (2:ℝ)^(p*4) = ((2:ℝ)^p)^4 from Real.rpow_mul_natCast (by norm_num) p 4]
    change (mul _ (mul _ base base) (mul _ base base)).Covers _ _
    convert fourth using 1; ring
  · rw [power]
    change (⟨2*2^96,2*2^96⟩ : WeightKnotBand).Covers (2^96) _
    simpa using twoBand_covers (by decide : 0<2^96)


theorem windowWeightStep_covers {p : ℝ} {base : WeightKnotBand} (hl : 0<base.lo)
    (h : base.Covers (2^96) ((2:ℝ)^p)) :
    (windowWeightStep (2^96) base).Covers (2^96) p (1/4) (weightRealStep 2 14) := by
  let S : ℕ := 2^96
  have hs : 0<S := by decide
  let x := weightRootSteps S ⟨2*S,2*S⟩ 14
  let r := weightRealStep 2 14
  have rpos : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have hx : x.Covers S r := weightRootSteps_covers hs (by norm_num) (twoBand_covers hs) _
  have ha := weightRootSteps_covers hs (one_div_pos.mpr (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p))
    (weightKnotBand_covers_recip hs hl h) 14
  have ea : weightRealStep (1/(2:ℝ)^p) 14 = r^(-p) := by
    dsimp [r,weightRealStep]
    rw [one_div,← Real.rpow_neg (by norm_num : (0:ℝ)≤2),←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  have hb := weightKnotBand_covers_recip hs (show 0<((x.sqrt S).sqrt S).lo by decide +kernel)
    (weightKnotBand_covers_sqrt hs (weightKnotBand_covers_sqrt hs hx))
  have eb : 1/Real.sqrt (Real.sqrt r)=r^(-(1/4:ℝ)) := by
    rw [Real.rpow_neg rpos.le,one_div,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul rpos.le]
    norm_num
  exact ⟨hx,ea ▸ ha,eb ▸ hb⟩

def weightStateAt (S : ℕ) (start step : WeightKnotState) : ℕ → WeightKnotState
  | 0 => start
  | n+1 => (weightStateAt S start step n).advance S step

/-- Every rounded node emitted by the archive has an enclosure of the true
weight at the stored (rounded-up) coordinate. The two positivity checks are
on the computed integer denominators. -/
theorem archive_weight_node {base : WeightKnotBand} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hl : 0<base.lo) (h : base.Covers (2^96) ((2:ℝ)^p))
    (i : ℕ) {u : WeightKnotState}
    (hu : u = weightStateAt (2^96) (windowWeightStart (2^96) base) (windowWeightStep (2^96) base) i)
    (hx : 0<u.x.lo) (hd : 0<u.a.lo+u.b.lo) :
    (u.node (2^96)).Covers (2^96) (geometricWeight p (1/4) ((u.x.hi:ℝ)/(2^96:ℕ))) := by
  subst u
  let S : ℕ := 2^96
  let start := windowWeightStart S base
  let step := windowWeightStep S base
  let r := weightRealStep 2 14
  have hr : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have cov (k : ℕ) : (weightStateAt S start step k).Covers S p (1/4) ((1/16)*r^k) := by
    induction k with
    | zero => simpa [weightStateAt,start,S] using windowWeightStart_covers h
    | succ k ih =>
      rw [pow_succ,←mul_assoc]
      exact weightKnotState_covers_advance (by decide) (mul_pos (by norm_num) (pow_pos hr k)) hr ih
        (windowWeightStep_covers hl h)
  exact weightKnotState_covers_node (by decide) hp (by constructor <;> norm_num) (cov i) hx hd



/-- The node assertion for one witness; only division by a positive stored
integer is used when extracting its outward endpoint. -/
def ArchiveWeightNodes (N : ℕ) (base : WeightKnotBand) : Prop :=
  ∀ i : ℕ, let u := weightStateAt (2^96) (windowWeightStart (2^96) base) (windowWeightStep (2^96) base) i
    0 < u.x.lo → 0 < u.a.lo+u.b.lo →
    (u.node (2^96)).Covers (2^96) (geometricWeight (2/Real.log N) (1/4) ((u.x.hi:ℝ)/(2^96:ℕ)))

theorem archiveWeightNodes40022 : ArchiveWeightNodes 40022 weightBase40022 := by
  have hp := window_exponent_40022
  intro i
  dsimp only
  intro hx hd
  exact archive_weight_node (by constructor <;> linarith only [hp.1,hp.2])
    (by decide) weightBase40022_covers i rfl hx hd

theorem archiveWeightNodes90014 : ArchiveWeightNodes 90014 weightBase90014 := by
  have hp := window_exponent_90014
  intro i
  dsimp only
  intro hx hd
  exact archive_weight_node (by constructor <;> linarith only [hp.1,hp.2])
    (by decide) weightBase90014_covers i rfl hx hd

theorem archiveWeightNodes90026 : ArchiveWeightNodes 90026 weightBase90026 := by
  have hp := window_exponent_90026
  intro i
  dsimp only
  intro hx hd
  exact archive_weight_node (by constructor <;> linarith only [hp.1,hp.2])
    (by decide) weightBase90026_covers i rfl hx hd

end BandCollapse
