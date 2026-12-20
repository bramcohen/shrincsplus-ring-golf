import Uniform2754HighSourceOrderedEventOrdMultiFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ)

def force (i : Helper) : Helper := {i with companion := true}

theorem force_one (i : Helper) {F : Pay} (h : admissible none F) :
    refValue k a none i F ≤ refValue k a none (force i) F := by
  let G := fun m c => F (m,c)
  have hm := backward_increasing k a i.pattern G h 4
  change backward k a i.pattern G 4 _ i.companion ≤ backward k a i.pattern G 4 _ true
  cases i.companion
  · exact hm.companion _
  exact le_rfl

theorem force_all (xs : List Helper) (F : Payout) (h : slices none F) :
    refFold k a none xs F ≤ refFold k a none (xs.map force) F := by
  induction xs generalizing F with
  | nil => exact le_rfl
  | cons i xs ih =>
    rw [refFold,List.map_cons,refFold]
    apply (force_one k a i (fold_slice k a none xs h)).trans
    apply ref_mono
    intro o
    exact ih _ (slices_cons none h o)

theorem constant_back (pat : Pat) (b : ℚ) (n : ℕ) :
    ∀ m c, backward k a pat (fun _ _ => b) n m c = b := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro m c
    cases c <;> simp only [backward,ih,Bool.false_eq_true,ite_false,ite_true] <;> ring

#print axioms force_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
