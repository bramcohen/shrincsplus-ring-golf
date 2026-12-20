import Uniform2754HighSourceOrderedEventOrdGuardLow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x z : Ticket)

def kept := sameLog k x (fun _ => True) z 44

theorem kept_iff {y w : Ticket} (h : past44 y w) :
    kept k x z y ↔ kept k x z w := by
  unfold kept sameLog
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [low_resolves k h x ht]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  simp only [onS,low_site k h ht]

abbrev LastDraw := Bool × Bool × Fin 255
def finalDraw (y : Ticket) : LastDraw :=
  (Event.turn y 44,Event.turn y 45,(Paths.splitRanks y.2).2)

theorem fresh_draw (τ : LastDraw) :
    probability (fun y => kept k x z y ∧ finalDraw y = τ) =
      probability (kept k x z) / 1020 :=
  turns_indep _ (fun _ _ a b c => kept_iff k x z ⟨a,b,c⟩) τ

theorem companion_law (hon : onS k x z 44) (s : Finset (Fin 3)) :
    probability (fun y => kept k x z y ∧ atomSet k x y = s) =
      probability (kept k x z) * compLaw k x s :=
  comp_law k x (fun _ hy => (hy.2.2 _ le_rfl).mpr hon) (fresh_draw k x z) s

#print axioms companion_law
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
