import CertificateWitnessBound

/-! # Enclosures of a physical interpolation window on a whole query interval -/
set_option autoImplicit false
namespace BandCollapse

private theorem find_closed_cell {x : ℕ → ℝ} {u : ℝ} (l r : ℕ)
    (hlr : l < r) (hl : x l ≤ u) (hr : u ≤ x r) :
    ∃ i, l ≤ i ∧ i < r ∧ u ∈ Set.Icc (x i) (x (i+1)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : x r ≤ u
    · exact ⟨r,by omega,by omega,he,hr⟩
    · have hlt : l < r := by
        by_contra! h
        obtain rfl : l=r := by omega
        exact he hl
      obtain ⟨i,h1,h2,h3⟩ := ih hlt (lt_of_not_ge he).le
      exact ⟨i,h1,by omega,h3⟩

private theorem nodalWindow_at_node {x v : ℕ → ℝ} {n j : ℕ}
    (hx : StrictMonoOn x (Set.Iic n)) (hj : j ≤ n) : nodalWindow x v n (x j)=v j := by
  rcases hj.eq_or_lt with rfl|hlt
  · exact nodalWindow_right hx le_rfl
  · rw [nodalWindow_on_cell (i:=j) hx hlt ⟨le_rfl,(hx.monotoneOn hj hlt (by omega))⟩]
    ring

/-- Any range of consecutive knot values bounds the interpolant on their
span. The first and last nodes also cover constant extension. -/
theorem nodalWindow_range_bound {x v : ℕ → ℝ} {n l r : ℕ} {u lo hi : ℝ}
    (hx : StrictMonoOn x (Set.Iic n)) (hlr : l ≤ r) (hr : r ≤ n)
    (left : x l ≤ u ∨ l=0) (right : u ≤ x r ∨ r=n)
    (nodes : ∀ j, l ≤ j → j ≤ r → v j ∈ Set.Icc lo hi) :
    nodalWindow x v n u ∈ Set.Icc lo hi := by
  by_cases xl : x l ≤ u
  · by_cases xr : u ≤ x r
    · rcases hlr.eq_or_lt with rfl|hlt
      · rw [le_antisymm xr xl,nodalWindow_at_node hx hr]
        exact nodes _ le_rfl le_rfl
      · obtain ⟨i,hli,hir,ui⟩ := find_closed_cell l r hlt xl xr
        have hin : i < n := hir.trans_le hr
        have ab : x i < x (i+1) := hx hin.le hin (by omega)
        rw [nodalWindow_on_cell hx hin ui]
        let s := (u-x i)/(x (i+1)-x i)
        have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ui.1) (sub_pos.mpr ab).le
        have ht : s ≤ 1 := (div_le_one (sub_pos.mpr ab)).mpr (by linarith [ui.2])
        have eqn : v i + (v (i+1)-v i)/(x (i+1)-x i)*(u-x i)=(1-s)*v i+s*v (i+1) := by dsimp [s]; ring
        rw [eqn]
        have lmem := nodes i hli hir.le
        have rmem := nodes (i+1) (by omega) hir
        have low := add_le_add (mul_le_mul_of_nonneg_left lmem.1 (sub_nonneg.mpr ht)) (mul_le_mul_of_nonneg_left rmem.1 hs)
        have high := add_le_add (mul_le_mul_of_nonneg_left lmem.2 (sub_nonneg.mpr ht)) (mul_le_mul_of_nonneg_left rmem.2 hs)
        exact ⟨by linarith only [low],by linarith only [high]⟩
    · obtain rfl := right.resolve_left xr
      rw [nodalWindow_right hx (lt_of_not_ge xr).le]
      exact nodes _ hlr le_rfl
  · obtain rfl := left.resolve_left xl
    rw [nodalWindow_left hx (lt_of_not_ge xl).le]
    exact nodes _ le_rfl hlr

private def wordRange (v : SampleVector) (start : ℕ) : ℕ → ℕ × ℕ
  | 0 => let w := v.data.word v.bits start; (w,w)
  | k+1 =>
    let p := wordRange v start k
    let w := v.data.word v.bits (start+k+1)
    (min p.1 w,max p.2 w)

private theorem wordRange_sound (v : SampleVector) (start k i : ℕ) (hl : start ≤ i) (hr : i ≤ start+k) :
    v.data.word v.bits i ∈ Set.Icc (wordRange v start k).1 (wordRange v start k).2 := by
  induction k with
  | zero =>
    obtain rfl : start=i := by omega
    simp [wordRange]
  | succ k ih =>
    by_cases h : i ≤ start+k
    · exact ⟨(min_le_left ..).trans (ih h).1,(ih h).2.trans (le_max_left ..)⟩
    · obtain rfl : i=start+k+1 := by omega
      exact ⟨min_le_right ..,le_max_right ..⟩

private def decodeWord (v : SampleVector) (w : ℕ) : ℚ :=
  ((w:ℚ)-2^(v.bits-1))/2^v.fractionalBits

private theorem decodeWord_mono (v : SampleVector) : Monotone (decodeWord v) :=
  fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr h) _) (by positivity)

private theorem decodeWord_val (v : SampleVector) (i : ℕ) :
    decodeWord v (v.data.word v.bits i)=v.val i := by
  simp [decodeWord,SampleVector.val,SampleVector.numerator]

/-- Propose the first knot satisfying the selected comparison. The range
test below verifies both outside bounds independently of the search. -/
private def firstKnot (v : SampleVector) (t : ℚ) (strict : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | fuel+1, l, r =>
    if r≤l then l else
      let m := (l+r)/2
      if (if strict then v.val m ≤ t else v.val m < t) then firstKnot v t strict fuel (m+1) r
      else firstKnot v t strict fuel l m

def windowRange (x v : SampleVector) (a b : ℚ) : Option (ℚ × ℚ) :=
  let n := x.lastIndex
  let fuel := n.log2+2
  let l := if x.val n ≤ a then n else firstKnot x a true fuel 0 n-1
  let r := firstKnot x b false fuel 0 n
  if l ≤ r ∧ r ≤ n ∧ (x.val l ≤ a ∨ l=0) ∧ (b ≤ x.val r ∨ r=n) then
    let m := wordRange v l (r-l)
    some (decodeWord v m.1,decodeWord v m.2)
  else none

theorem windowRange_sound (x v : SampleVector) (order : StrictMonoOn x.val (Set.Iic x.lastIndex))
    {a b : ℚ} {bounds : ℚ × ℚ} (h : windowRange x v a b=some bounds) {y : ℝ}
    (hy : y ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    packedInterpolant x v y ∈ Set.Icc (bounds.1:ℝ) (bounds.2:ℝ) := by
  let n := x.lastIndex
  let l := if x.val n ≤ a then n else firstKnot x a true (n.log2+2) 0 n-1
  let r := firstKnot x b false (n.log2+2) 0 n
  let good := l ≤ r ∧ r ≤ n ∧ (x.val l ≤ a ∨ l=0) ∧ (b ≤ x.val r ∨ r=n)
  change (if good then some (decodeWord v (wordRange v l (r-l)).1,decodeWord v (wordRange v l (r-l)).2)
    else none) = some bounds at h
  by_cases ok : good
  · rw [ite_eq_left ok] at h
    cases Option.some.inj h
    obtain ⟨hlr,hr,hl,hb⟩ := ok
    apply nodalWindow_range_bound (fun _ hi _ hj hh => Rat.cast_lt.mpr (order hi hj hh)) hlr hr
      (hl.imp_left (fun h => (Rat.cast_le.mpr h).trans hy.1)) (hb.imp_left (fun h => hy.2.trans (Rat.cast_le.mpr h)))
    intro j hj hj'
    have w := wordRange_sound v l (r-l) j hj (by omega)
    rw [← decodeWord_val]
    exact ⟨Rat.cast_le.mpr (decodeWord_mono v w.1),Rat.cast_le.mpr (decodeWord_mono v w.2)⟩
  · simp [ok] at h

end BandCollapse
