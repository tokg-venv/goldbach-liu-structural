import CertificateWindowMesh

/-! # Exact rational sampling of the archived interpolation windows -/
set_option autoImplicit false
namespace BandCollapse

/-- Bisection with structural recursion on a bound for the bracket width.
This form also reduces directly when the kernel checks a concrete sample. -/
private def searchCells (x : ℕ → ℚ) (t : ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo+1 < hi then
      let m := (lo+hi)/2
      if x m ≤ t then searchCells x t fuel m hi else searchCells x t fuel lo m
    else lo

private theorem searchCells_brackets (x : ℕ → ℚ) (t : ℚ) (fuel lo hi : ℕ)
    (hcap : hi-lo ≤ fuel) (hh : lo<hi) (hl : x lo ≤ t) (hr : t < x hi) :
    let i := searchCells x t fuel lo hi
    lo ≤ i ∧ i < hi ∧ x i ≤ t ∧ t < x (i+1) := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    rw [searchCells]
    by_cases h : lo+1 < hi
    · rw [ite_eq_left h]
      by_cases hleft : x ((lo+hi)/2) ≤ t
      · rw [ite_eq_left hleft]
        have hbr := ih ((lo+hi)/2) hi (by omega) (by omega) hleft hr
        exact ⟨(by omega : lo ≤ (lo+hi)/2).trans hbr.1,hbr.2⟩
      · rw [ite_eq_right hleft]
        have hbr := ih lo ((lo+hi)/2) (by omega) (by omega) hl (lt_of_not_ge hleft)
        exact ⟨hbr.1,hbr.2.1.trans (by omega),hbr.2.2⟩
    · rw [ite_eq_right h]
      have he : lo+1=hi := by omega
      exact ⟨le_rfl,hh,hl,he ▸ hr⟩

/-- Exact physical sample, with constant extension by the endpoint values
outside the mesh, including a mesh with a single node. -/
def rationalMeshSample (x v : ℕ → ℚ) (n : ℕ) (t : ℚ) : ℚ :=
  if t ≤ x 0 then v 0 else if x n ≤ t then v n else
    let i := searchCells x t n 0 n
    v i + (v (i+1)-v i)/(x (i+1)-x i)*(t-x i)

/-- The searched rational samples are the real physical windows used in
the operator bound. No integer sample needs to coincide with a mesh node. -/
theorem rationalMeshSample_correct {x v : ℕ → ℚ} {n : ℕ} (hx : StrictMonoOn x (Set.Iic n))
    (t : ℚ) :
    nodalWindow (fun j => (x j:ℝ)) (fun j => (v j:ℝ)) n (t:ℝ) = (rationalMeshSample x v n t:ℝ) := by
  have hm : StrictMonoOn (fun j => (x j:ℝ)) (Set.Iic n) :=
    fun _ hi _ hj h => Rat.cast_lt.mpr (hx hi hj h)
  unfold rationalMeshSample
  split_ifs with h0 hn
  · exact nodalWindow_left hm (Rat.cast_le.mpr h0)
  · exact nodalWindow_right hm (Rat.cast_le.mpr hn)
  · have h0' := lt_of_not_ge h0
    have hn' := lt_of_not_ge hn
    have hnn : 0<n := by
      by_contra! h
      have he : n=0 := by omega
      subst n
      exact h0'.not_gt hn'
    let i := searchCells x t n 0 n
    have hh := searchCells_brackets x t n 0 n (by omega) hnn h0'.le hn'
    rw [nodalWindow_on_cell (v := fun j => (v j:ℝ)) (i := i) hm hh.2.1
      ⟨Rat.cast_le.mpr hh.2.2.1,(Rat.cast_lt.mpr hh.2.2.2).le⟩]
    push_cast
    rfl

end BandCollapse
