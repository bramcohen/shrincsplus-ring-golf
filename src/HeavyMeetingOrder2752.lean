import HeavyMeetingJoin2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
variable (f : Option (Fin 4)) (F : Finset (Fin q))
variable (h : Forced k a r z f F)
  (u : Fin (number k a r z.val) ≃ ↥(initial k a r z))
  (v : Fin (arrived k a r z - compulsory f) ≃ ↥(incoming k a r z \ F))
  (w : Fin (compulsory f) ≃ ↥F)

def ordering (proof : Forced k a r z f F) :
    Positions (number k a r z.val) (arrived k a r z) f ≃ ↥(labels k a r z) :=
  joinLists u (joinLists v w (sdiff_union_of_subset (Forced.sub k a r z f F proof)).symm
    sdiff_disjoint) (labels_eq k a r z) (separate k a r z)

theorem start_ok (t : WordTariff.Data)
    (j : Positions (number k a r z.val) (arrived k a r z) f) :
    (draw k a r z (ordering k a r z f F u v w h j)).1 ∈
      starts (WordTariff.inputs t k z) (number k a r z.val) (arrived k a r z) f j := by
  rcases j with j|(j|j)
  · exact mem_singleton.mpr ((zero_iff k a r z _).mpr (u j).property)
  · exact ordinary_start k a r z _ (mem_sdiff.mp (v j).property).1
  exact mem_singleton.mpr ((enter_iff k a r z _ (f.getD 0)).mpr
    (h.at_turn (w j).val (w j).property))

def listOfCard {n : ℕ} (A : Finset (Fin q)) (eq : A.card = n) : Fin n ≃ ↥A :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans eq)).symm

def ordinaryOrder (proof : Forced k a r z f F) :
    Fin (arrived k a r z - compulsory f) ≃ ↥(incoming k a r z \ F) :=
  listOfCard _ (by rw [card_sdiff_of_subset (Forced.sub k a r z f F proof),proof.size]; rfl)

#print axioms start_ok
end Meeting
end
end Uniform2752.Heavy.Middle
