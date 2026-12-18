import Uniform2754HighSourceOrbitRefresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable (t : Fin 46) (c : ℕ) (out : Bool) (x z : Ticket)

def actualTicket (v : Bool) := if v then invert t (refillTail t c x z) else x
def virtualTicket (v : Bool) := if v then refillTail t c x z else invert t (refillTail t c x z)

theorem invertKnown (x : Ticket) : known t c (invert t x) x := by
  unfold known invert
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (ne_of_lt h),fun _ _ => rfl⟩

theorem invertHolds (x : Ticket) : holds t c (invert t x) x := by
  unfold holds invert
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => if_neg (ne_of_gt h),fun _ _ => rfl,rfl⟩

theorem knownTrans {a b d : Ticket} (u : known t c a b) (v : known t c b d) : known t c a d :=
  ⟨u.1.trans v.1,fun j h => (u.2.1 j h).trans (v.2.1 j h),
    fun j h => (u.2.2 j h).trans (v.2.2 j h)⟩

theorem independent (v : Bool) : holds t c (virtualTicket t c x z v) z := by
  have q := forcedTail t c x z
  cases v with
  | true => exact q
  | false =>
    have p := invertHolds t c (refillTail t c x z)
    exact ⟨fun j h => (p.1 j h).trans (q.1 j h),
      fun j h => (p.2.1 j h).trans (q.2.1 j h),p.2.2.trans q.2.2⟩

theorem branchBridge (v : Bool) (e : Event.turn x t.val=out) :
    bridge t c out (actualTicket t c x z v) (virtualTicket t c x z v) x := by
  cases v with
  | false =>
    refine ⟨knownTrans t c (invertKnown t c _) (preservedTail t c x z),?_,?_⟩
    · exact (invertTime t _).trans (congrArg (!·) (edge t c x z))
    · simp only [actualTicket,Bool.false_eq_true,if_false,e,if_true]
      exact ⟨fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  | true =>
    have u := invertKnown t c (refillTail t c x z)
    refine ⟨⟨u.1.symm,fun j h => (u.2.1 j h).symm,fun j h => (u.2.2 j h).symm⟩,?_,?_⟩
    · simp only [actualTicket,virtualTicket,if_true,invertTime,Bool.not_not]
    · have h := invertHolds t c (refillTail t c x z)
      have n : (!out) ≠ out := by cases out <;> decide
      simp only [actualTicket,virtualTicket,if_true,invertTime,edge,e,if_neg n]
      exact ⟨fun j m => (h.1 j m).symm,fun j m => (h.2.1 j m).symm,h.2.2.symm⟩
#print axioms branchBridge
#print axioms independent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
