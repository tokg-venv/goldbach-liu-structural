import CertificateWeightPowers
import CertificatePackedData

/-! # A dyadic grid of verified upper bounds for the two-line energy weight -/
set_option autoImplicit false
namespace BandCollapse

structure EnergyGrid where
  lowP : ℕ
  lowQ : ℕ
  highP : ℕ
  highQ : ℕ
  roots : SampleTree

def energyGridPoint (i : ℕ) : ℚ := (((257+i%256)*2^(i/256):ℕ):ℚ)/4096

def energyGridIndex (x : ℚ) : ℕ :=
  let v := (x*4096).floor.toNat
  let octave := v.log2-8
  256*octave+((v >>> octave)-256)

def EnergyGrid.rootPair (g : EnergyGrid) (i : ℕ) : ℚ × ℚ :=
  let w := g.roots.word 96 i
  ((((w >>> 48):ℕ):ℚ)/2^32,(((w % 2^48):ℕ):ℚ)/2^32)

def EnergyGrid.upper (g : EnergyGrid) (i : ℕ) : ℚ :=
  let (u,v) := g.rootPair i
  u*v/(u+v)

def EnergyGrid.checkPoint (g : EnergyGrid) (i : ℕ) : Bool :=
  let x := energyGridPoint i
  let roots := g.rootPair i
  if 1≤x then decide (x^g.highP ≤ roots.1^g.highQ ∧ x ≤ roots.2^4)
  else decide (x^g.lowP ≤ roots.1^g.lowQ ∧ x ≤ roots.2^4)

def EnergyGrid.checked (g : EnergyGrid) : ℕ → Bool
  | 0 => true
  | i+1 => g.checked i && g.checkPoint i

def EnergyGrid.checkedRange (g : EnergyGrid) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => g.checkedRange start k && g.checkPoint (start+k)

theorem energyGrid_checked_extend (g : EnergyGrid) (start k : ℕ) (prev : g.checked start=true)
    (piece : g.checkedRange start k=true) : g.checked (start+k)=true := by
  induction k with
  | zero => simpa using prev
  | succ k ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp piece
    exact Bool.and_eq_true_iff.mpr ⟨ih hl,hr⟩

private theorem energyGrid_check_of_lt (g : EnergyGrid) (n i : ℕ) (h : g.checked n=true) (hi : i<n) :
    g.checkPoint i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨prev,last⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact ih prev lt
    · exact last

/-- This upper bound is valid anywhere to the left of the supplied
endpoint, including a full interpolation cell. -/
theorem energyGrid_upper_sound {g : EnergyGrid} {α : ℝ} (hα : 0≤α) (hs : α≤1/8)
    (hQ₁ : 0<g.lowQ) (hQ₂ : 0<g.highQ)
    (he : 2*α ∈ Set.Icc ((g.lowP:ℝ)/g.lowQ) ((g.highP:ℝ)/g.highQ)) {n i : ℕ}
    (h : g.checked n=true) (hi : i<n) {x : ℝ} (hx : 0<x) (hx' : x≤energyGridPoint i) :
    x^(2*α)/(1+x^(-2*((1/8:ℝ)-α))) ≤ (g.upper i:ℝ) := by
  have checked := energyGrid_check_of_lt g n i h hi
  unfold EnergyGrid.checkPoint at checked
  have xPos : 0<energyGridPoint i := by unfold energyGridPoint; positivity
  have hU : 0≤(g.rootPair i).1 := by unfold EnergyGrid.rootPair; positivity
  have hV : 0≤(g.rootPair i).2 := by unfold EnergyGrid.rootPair; positivity
  dsimp only at checked
  split_ifs at checked with h1
  · have ⟨a,b⟩ := of_decide_eq_true checked
    exact certificate_weight_upper _ _ _ _ _ xPos hU hV hQ₂ a b hα hs (by simpa [h1] using he.2) hx hx'
  · have ⟨a,b⟩ := of_decide_eq_true checked
    exact certificate_weight_upper _ _ _ _ _ xPos hU hV hQ₁ a b hα hs (by simpa [h1] using he.1) hx hx'

open Lean Elab Term

/-- Propose an integer upper root by bisection. Point checks in the kernel
validate the result independently. -/
private def upperRoot (A D p q : ℕ) : ℕ := Id.run do
  let target := A^p * 2^(32*q)
  let den := D^p
  let mut lo := 0
  let mut hi := 2^48
  for _ in [:48] do
    let mid := (lo+hi)/2
    if mid^q * den < target then lo := mid+1 else hi := mid
  return hi

/-- Embed exact integer proposals as ordinary kernel numerals. -/
elab "energy_grid " lp:num lq:num hp:num hq:num : term => do
  let mut leaves := #[]
  for b in [:112] do
    let mut packed := 0
    for j in [:64] do
      let i := 64*b+(63-j)
      let a := (257+i%256)*2^(i/256)
      let (p,q) := if 4096≤a then (hp.getNat,hq.getNat) else (lp.getNat,lq.getNat)
      let u := upperRoot a 4096 p q
      let v := upperRoot a 4096 1 4
      if u ≥ 2^48 || v ≥ 2^48 then throwError "root outside packed domain"
      packed := (packed <<< 96) + (u <<< 48) + v
    leaves := leaves.push (64,mkApp2 (mkConst ``SampleTree.leaf) (mkRawNatLit 64) (mkRawNatLit packed))
  for _ in [:7] do
    let mut next := #[]
    for i in [:((leaves.size+1)/2)] do
      let (n,l) := leaves[2*i]!
      if 2*i+1 < leaves.size then
        let (m,r) := leaves[2*i+1]!
        next := next.push (n+m,mkApp3 (mkConst ``SampleTree.branch) (mkRawNatLit n) l r)
      else next := next.push (n,l)
    leaves := next
  return mkAppN (mkConst ``EnergyGrid.mk)
    #[mkRawNatLit lp.getNat,mkRawNatLit lq.getNat,mkRawNatLit hp.getNat,mkRawNatLit hq.getNat,leaves[0]!.2]

/-- Keep the kernel reduction cache bounded by checking blocks of 64 grid points. -/
elab "check_energy_grid " result:ident " on " grid:ident : command => do
  let mut previous : TSyntax `term ← `(rfl)
  for i in [:112] do
    let pos := Syntax.mkNumLit (toString (i*64))
    let last := Syntax.mkNumLit (toString ((i+1)*64))
    let name := mkIdent (result.getId.appendAfter ("_block"++toString i))
    Lean.Elab.Command.elabCommand (← `(private theorem $name : EnergyGrid.checked $grid $last=true :=
      energyGrid_checked_extend $grid $pos 64 $previous (by decide +kernel)))
    previous := name
  Lean.Elab.Command.elabCommand (← `(theorem $result : EnergyGrid.checked $grid 7168=true := $previous))

end BandCollapse
