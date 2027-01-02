import Uniform2752InteriorJointPositiveTerms

/-! JointRunPins2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {q : ℕ} {J : Type} (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket) (tag : Pins J)
local notation "Y" => putCols k f (a,r) tag

theorem centerPins (s : ℕ) (hs : s ≤ 44) :
    centersAt k Y.1 Y.2 s = centersAt k a r s := by
  ext i
  simp only [centersAt,mem_filter,mem_univ,true_and]
  have left : Helpers.site k (Y.1 i) s = Helpers.site k (a i) s :=
    congrArg Fin.val (sitesPut k f a r tag i s hs)
  have right : Helpers.site k Y.2 s = Helpers.site k r s :=
    congrArg Fin.val (sitePut k r tag.2 s hs)
  rw [left,right]

theorem arrivePins (s : ℕ) (hs : s < 44) :
    arrive k Y.1 Y.2 s = arrive k a r s := by
  rw [Sites.enter,Sites.enter k a r,centerPins k f a r tag (s+1) hs,
    centerPins k f a r tag s hs.le]

theorem exitsPins (b : Fin 11) :
    exits k Y.1 Y.2 (4*b.val) 4 = exits k a r (4*b.val) 4 := by
  unfold exits
  refine Finset.biUnion_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  unfold leave
  rw [centerPins k f a r tag (4*b.val+i) (by omega),centerPins k f a r tag (4*b.val+i+1) (by omega)]

theorem measuredPins (hq : q ≤ 28) (x : Desc k q) :
    measured hq Y.1 Y.2 x = measured hq a r x := by
  have centers (b : Fin 12) := centerPins k f a r tag (4*b.val) (by omega)
  simp only [measured,centersPut k f a r tag,centers,exitsPins k f a r tag]

theorem maskPins : physicalMask k Y.1 Y.2 = physicalMask k a r := by
  funext b
  have e (i : ℕ) (hi : i < 4) :
      unresolved k Y.1 Y.2 (4*b.val+i) = unresolved k a r (4*b.val+i) := by
    unfold unresolved
    exact decide_eq_decide.mpr (unresPins k f a r tag (4*b.val+i) (by omega))
  apply Fin.ext
  simp only [physicalMask,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]

theorem orderPins (S : Source k q) (i : TermIndex q) :
    orderedTerm S Y a r i =
      let d := S.get Y.1 Y.2
      d.firstMass a i.1 *
        (∏ j, slotMass (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r)
          (d.slot j) j.val (i.2.1 j)) *
        ∏ j : Fin 44, orderMass (arrive k a r j.val \ d.removeAt j) (i.2.2 j) := by
  apply congrArg (_ * ·)
  refine prod_congr rfl ?_
  intro j _
  change orderMass (arrive k Y.1 Y.2 j.val \ (S.get Y.1 Y.2).removeAt j) (i.2.2 j) = _
  rw [arrivePins k f a r tag j.val j.isLt]

#print axioms centerPins
#print axioms arrivePins
#print axioms exitsPins
#print axioms measuredPins
#print axioms maskPins
#print axioms orderPins
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
