import Uniform2754IncompleteSideEval

namespace Uniform2754.SideEval

variable (left : Nat → Nat) (fee : Nat → Nat → Nat) (gap stop scale : Nat)

def stateAt (r : Nat) := build left fee gap stop scale (stop-r)

theorem pending (n b : Nat) (hn : n ≤ stop) (lo : stop-n < b) (hi : b ≤ stop)
    (reach : left b ≤ stop-n+gap) :
    (b,(stateAt left fee gap stop scale b).row) ∈
      (build left fee gap stop scale n).pending := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [build]
    simp only [step,List.mem_filter,List.mem_cons,decide_eq_true_eq]
    refine ⟨?_,reach⟩
    by_cases e : b = stop-(n+1)+1
    · left
      have eq : stop-b = n := by omega
      unfold stateAt
      rw [eq,e]
    right
    exact ih (by omega) (by omega) (by omega)

theorem listed (r b : Nat) (lo : r < b) (hi : b ≤ stop) (reach : left b ≤ r+gap) :
    (b,(stateAt left fee gap stop scale b).row) ∈
      (stateAt left fee gap stop scale r).pending :=
  pending left fee gap stop scale (stop-r) b (by omega) (by omega) hi (by omega)

theorem rowEq (r : Nat) (lo : r < stop) :
    (stateAt left fee gap stop scale r).row =
      ⟨0,(stateAt left fee gap stop scale r).pending.map fun u =>
        (left u.1,fee u.1 (u.2.read (r+gap+1)))⟩ := by
  unfold stateAt
  rw [show stop-r = stop-r-1+1 by omega, build]
  have eq : stop-(stop-r-1+1) = r := by omega
  rw [eq]
  rfl

#print axioms listed
#print axioms rowEq
end Uniform2754.SideEval
