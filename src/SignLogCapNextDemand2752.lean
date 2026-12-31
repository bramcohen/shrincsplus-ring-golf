import SignLogCapDescendant2752

/-! See docs/reduction/SignLogCapNextDemand2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace NextDemand

variable {V W : Type} (r : V → V → Bool) (xs ys : List V) {m : Nat}

theorem progress (hm : m < (disc r xs ys (stopStep xs ys)).length) :
    emitHalfStep r xs ys m ≤ emitHalfStep r xs ys (m+1) := by
  have hit := le_disc_emitHalfStep r xs ys (m := m+1) hm
  by_contra! bad
  have := disc_lt_of_lt_emitHalfStep r xs ys bad
  omega

theorem reuse (hm : m < (disc r xs ys (stopStep xs ys)).length)
    (more : m < (disc r xs ys (emitHalfStep r xs ys m)).length) :
    emitHalfStep r xs ys (m+1) = emitHalfStep r xs ys m := by
  apply Nat.le_antisymm _ (progress r xs ys hm)
  by_contra! bad
  have := disc_lt_of_lt_emitHalfStep r xs ys bad
  omega

theorem gap {i : Nat} (lo : emitHalfStep r xs ys m ≤ i)
    (hi : i < emitHalfStep r xs ys (m+1))
    (hm : m ≤ (disc r xs ys (stopStep xs ys)).length) :
    (disc r xs ys i).length = m := by
  have lower := (le_disc_emitHalfStep r xs ys hm).trans (disc_prefix r xs ys lo).length_le
  have upper := disc_lt_of_lt_emitHalfStep r xs ys hi
  omega

theorem skip {i : Nat} (lo : emitHalfStep r xs ys m ≤ i)
    (hi : i+1 < emitHalfStep r xs ys (m+1))
    (hm : m ≤ (disc r xs ys (stopStep xs ys)).length) :
    newp r xs ys i = [] := by
  have before := gap r xs ys lo (by omega) hm
  have after := gap r xs ys (Nat.le_step lo) hi hm
  rw [disc,List.length_append,before] at after
  exact List.length_eq_zero_iff.mp (by omega)

theorem select {cap : Nat} (f : V × V → W)
    (hm : m < min cap (disc r xs ys (stopStep xs ys)).length) :
    ∃ q, emitHalfStep r xs ys (m+1) = q+1 ∧
      (disc r xs ys q).length ≤ m ∧
      m - (disc r xs ys q).length < (newp r xs ys q).length ∧
      (((disc r xs ys (stopStep xs ys)).take cap).map f)[m]? =
        ((newp r xs ys q)[m - (disc r xs ys q).length]?).map f := by
  have room : m < cap := by omega
  have hit := le_disc_emitHalfStep r xs ys (m := m+1) (by omega)
  have bound := emitHalfStep_le r xs ys (m+1)
  cases eq : emitHalfStep r xs ys (m+1) with
  | zero =>
    rw [eq,disc,List.length_nil] at hit
    omega
  | succ q =>
    rw [eq] at hit bound
    have lo : (disc r xs ys q).length ≤ m := by
      have := disc_lt_of_lt_emitHalfStep r xs ys (u := q) (m := m+1) (by omega)
      omega
    refine ⟨q,rfl,lo,?_,?_⟩
    · rw [disc,List.length_append] at hit
      omega
    · obtain ⟨rest,pre⟩ := disc_prefix r xs ys bound
      rw [List.getElem?_map,List.getElem?_take_of_lt room,← pre,
        List.getElem?_append_left hit,disc,List.getElem?_append_right lo]

end NextDemand
end Uniform2752.GiveUp.LogRows.Orders
