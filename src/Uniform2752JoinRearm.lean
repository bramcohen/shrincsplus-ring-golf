import Uniform2752JoinState

/-! The root has no allocation limit. Give it room for one offer at
a time without changing the cursor or the pending suffix. -/

namespace Uniform2752.JoinState
open Uniform2752.JoinReuse
set_option autoImplicit false

theorem Frame.rearm {test : Pair → Bool} {nx ny cap a cur p : Nat} {out : List Pair}
    (h : Frame test nx ny cap a cur p out) :
    Frame test nx ny (out.length+1) a cur p out := by
  unfold Frame at h ⊢
  split at h <;> rename_i eq
  · rw [if_pos eq]
    exact ⟨h.limit,Nat.le_succ _,h.seen⟩
  · obtain ⟨k,n,pos,len,inv⟩ := h
    rw [if_neg eq]
    exact ⟨k,n,pos,len,inv.limit,Nat.le_succ _,inv.seen⟩

#print axioms Frame.rearm
end Uniform2752.JoinState
