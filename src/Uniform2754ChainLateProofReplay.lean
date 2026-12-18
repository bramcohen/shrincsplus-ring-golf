import Uniform2754ChainLateProofRecord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {b : Bucket n} {a : Schedule n j} {owner : Fin n}

def served (k : Fin 3) (x : Ticket) (b : Bucket n) (t : ℕ) :=
  Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t ∨
    Immediate (Event.tapes k b) (Event.path k x) t

theorem replayAll (hj : j < 44) (s : ∀ i, Exit k x b a owner i)
    (ok : ∀ t, selected k x b t.val (a t)) {y : Bucket n}
    (e : history (recorded hj s).H y) (t : Fin j) : served k x y t.val := by
  have data (i : Fin n) (r : ℕ) (g : Logged a i r) := (s i).hasLog g (y:=y i) (e i)
  have obs := ok t
  cases h : a t with
  | inl q =>
    obtain ⟨i,u⟩ := q
    rw [h,selected] at obs
    have fr := data i _ (.single t u h)
    left
    cases u
    · right
      refine ⟨i,?_,?_⟩
      · change Alias29.step ((Event.path k (y i)).site t.val) (!((Event.path k (y i)).dir t.val)) = _
        rw [fr.1 t.val (by omega),fr.2.1 t.val (by omega)]
        exact obs.1
      · change Event.digits x t.val ≤ Event.digits (y i) t.val
        rw [fr.2.2]
        exact obs.2 rfl
    · left
      exact ⟨i,(fr.1 _ le_rfl).trans obs.1⟩
  | inr p =>
    rw [h,selected] at obs
    right
    intro z
    have fr := data (p z) _ (.double t p z h rfl)
    refine ⟨p z,?_⟩
    change Pair ((Event.path k (y (p z))).site (t.val+1)) _
    rw [fr.1 _ (by omega)]
    exact obs.2 z
#print axioms replayAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
