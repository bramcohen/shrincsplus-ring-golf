import Alias29ContactsEvents
import Uniform2752MarkedJoint
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

/-- Entering the target center from a different site. -/
def arrival (k : Fin 3) (r : Ticket) (t : ℕ) : Finset Ticket :=
  univ.filter fun x => (Event.path k x).site t ≠ (Event.path k r).site t ∧
    (Event.path k x).site (t+1) = (Event.path k r).site (t+1)

private theorem forced_visit {k : Fin 3} {r x : Ticket} {t : ℕ}
    (h : x ∈ arrival k r t) :
    (Event.path k x).site t = source ((Event.path k r).site t) ((Event.path k r).dir t) ∧
    (Event.path k x).site (t+1) = (Event.path k r).site (t+1) := by
  simp only [arrival,mem_filter,mem_univ,true_and] at h
  refine ⟨?_,h.2⟩
  have e := h.2
  rw [Path.follows, Path.follows] at e
  exact (requiredSource h.1 e).1

theorem arrival_empty (k : Fin 3) (r : Ticket) (t : ℕ) (smallRange : 4+k.val+t ≤ 10) :
    arrival k r t = ∅ := by
  have small (x : Ticket) : ((Event.path k x).site t).val < 1024 := by
    refine lt_of_lt_of_le (path_lt _ _ (Event.owner k x).isLt t) ?_
    rw [Event.width,show (16 : ℕ) = 2^4 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4+k.val+t ≤ 10 by omega)
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have e := congrArg Fin.val (forced_visit hx).1
  have ax := small x
  have ar := small r
  have d : ((Event.path k r).dir t).toNat ≤ 1 := by cases (Event.path k r).dir t <;> decide
  simp only [source] at e
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem arrival_rate (k : Fin 3) (r : Ticket) (t : ℕ) (ht : t < 44) :
    (arrival k r t).card * 4096 ≤ Fintype.card Ticket := by
  by_cases big : 11 ≤ 4+k.val+t
  · have h : ceiling (Event.width k*2^t) * 2048 ≤ Event.width k*2^t := by
      rw [Event.width,show (16 : ℕ) = 2^4 by decide,← pow_add,← pow_add]
      exact ceilingPower big (by decide)
    exact ticket_rate k (arrival k r t) t 1 ht
      (source ((Event.path k r).site t) ((Event.path k r).dir t)) ((Event.path k r).site (t+1))
      (fun _ hx => (forced_visit hx).1) (fun _ hx => (forced_visit hx).2)
      h (e := 2) (by decide)
  rw [arrival_empty k r t (by omega), card_empty, Nat.zero_mul]
  exact Nat.zero_le _

#print axioms arrival_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
