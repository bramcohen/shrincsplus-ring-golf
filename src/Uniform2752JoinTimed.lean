import Uniform2752JoinState

/-! Every suspended output uses indices which had already been
drawn when that output was emitted. -/

namespace Uniform2752.JoinState
open Uniform2752.JoinReuse Uniform2752.JoinCursor
set_option autoImplicit false

variable {ok : Pair → Bool} {nx ny cap a cur p : Nat} {out : List Pair}

theorem Frame.emitted (h : Frame ok nx ny cap a cur p out) {z : Pair} (mem : z ∈ out) :
    time z < a + (if cur = 0 then 0 else 1) := by
  have before {n : Nat} {q : List Pair} (inv : Inv ok nx ny cap n out q) : time z < n := by
    have e : z ∈ stream ok nx ny n := by rw [← inv.seen];exact List.mem_append_left _ mem
    obtain ⟨k,hk,hit⟩ := List.mem_flatMap.mp e
    rw [((mem_step ok nx ny).mp hit).2.2.2]
    exact List.mem_range.mp hk
  by_cases zero : cur = 0
  · subst cur
    exact before h.fresh
  · obtain ⟨_,_,_,_,inv⟩ := h.live zero
    rw [if_neg zero]
    exact before inv

#print axioms Frame.emitted
end Uniform2752.JoinState
