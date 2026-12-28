import Uniform2752JoinPartner

/-! State of a suspended non-root producer. A saved cursor can point
just beyond the final partner. The remaining list may then be empty
even though the physical cursor is nonzero. -/

namespace Uniform2752.JoinState
open Uniform2752.JoinReuse Uniform2752.JoinCursor Uniform2752.JoinPartner
set_option autoImplicit false

/-- p is the partner START for this step. cur is the raw byte address. -/
def Frame (test : Pair → Bool) (nx ny cap a cur p : Nat) (out : List Pair) : Prop :=
  if cur = 0 then Inv test nx ny cap a out []
  else ∃ k n, cur = p + 32*k ∧ k+n = width nx ny a ∧
    Inv test nx ny cap (a+1) out (pending test a k n)

variable {test : Pair → Bool} {nx ny cap a cur p : Nat} {out : List Pair}

theorem start : Frame test nx ny cap 0 0 p [] := by
  simpa only [Frame,if_true] using
    (JoinCursor.start : Inv test nx ny cap 0 [] [])

theorem Frame.prefix (h : Frame test nx ny cap a cur p out) :
    out = (first test nx ny cap).take out.length := by
  unfold Frame at h
  split at h
  · exact resume h
  · obtain ⟨_,_,_,_,inv⟩ := h
    exact resume inv

theorem Frame.full (h : Frame test nx ny cap a cur p out) (limit : out.length = cap) :
    out = first test nx ny cap := by
  unfold Frame at h
  split at h
  · exact finish h (Or.inl limit)
  · obtain ⟨_,_,_,_,inv⟩ := h
    exact finish inv (Or.inl limit)

theorem Frame.fresh (h : Frame test nx ny cap a 0 p out) :
    Inv test nx ny cap a out [] := by
  simpa only [Frame,if_true] using h

theorem Frame.live (h : Frame test nx ny cap a cur p out) (saved : cur ≠ 0) :
    ∃ k n, cur = p + 32*k ∧ k+n = width nx ny a ∧
      Inv test nx ny cap (a+1) out (pending test a k n) := by
  simpa only [Frame,if_neg saved] using h

theorem Frame.delivered (h : Frame test nx ny cap a 0 p out)
    (left : (a+2)/2 ≤ nx) (right : (a+1)/2 ≤ ny) :
    Inv test nx ny cap (a+1) out (pending test a 0 (width nx ny a)) :=
  begin_row h.fresh (by omega)

theorem advanced (h : Inv test nx ny cap (a+1) out []) :
    Frame test nx ny cap (a+1) 0 p out := by
  simpa only [Frame,if_true] using h

theorem saved {k n i : Nat} (suffix : k+n = width nx ny a) (hi : i < n)
    (h : Inv test nx ny cap (a+1) out (pending test a (k+i+1) (n-(i+1)))) :
    Frame test nx ny cap a (p+32*(k+i+1)) p out := by
  unfold Frame
  rw [if_neg (by omega)]
  exact ⟨k+i+1,n-(i+1),rfl,by omega,h⟩

#print axioms Frame.prefix
#print axioms Frame.full
#print axioms Frame.delivered
#print axioms saved
end Uniform2752.JoinState
