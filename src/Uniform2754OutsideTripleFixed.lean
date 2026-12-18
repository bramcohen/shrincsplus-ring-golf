import Uniform2754OutsideTripleResidualCylinder
import Uniform2754OutsideTripleAudit
import Uniform2754OutsideTriplePhysicalPositive
import Uniform2754OutsideTriplePhysicalCarry
import Uniform2754OutsideTripleAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
variable {n : ℕ} (k : Fin 3) (j : ℕ) (v : Names n) (y : Routes n)

/-- No separate firstSuccess sweep is needed at a marked route. -/
def markedRate :=
  Masks.ind (marks k j v y) * ((∏ i,byMasks k j (skeleton y) i) * lastRoll k y)

theorem marked_eq (hj : j ≤ 27) :
    Masks.ind (marks k j v y) * rollRate k y j = markedRate k j v y := by
  by_cases m : marks k j v y
  · have ok : firstSuccess k j y := by
      rw [firstSuccess,show 45-j = (43-j)+2 by omega]
      exact calendarJoined (s:=v.1) m.1 m.2.1 m.2.2 _
    simp only [rollRate,markedRate,Masks.ind,if_pos ok,one_mul]
  simp only [markedRate,Masks.ind,if_neg m,zero_mul]

def responsePass (a : Roster n) :=
  acceptsProbes j (Physical.gather j k a.2 v a.1) ∧ ∀ h, assigned k j a.2 v h (a.1 h)

theorem fixed_response (hj : j ≤ 27) :
    (avg fun z : Ends n => avg fun w : Panels n =>
        Masks.ind (responsePass k j v (growAll (endAssign y z) w))) =
    markedRate k j v y := by
  have eq (z : Ends n) (w : Panels n) :
      Masks.ind (responsePass k j v (growAll (endAssign y z) w)) =
      Masks.ind (marks k j v y) * Masks.ind (deepAt j k n
        (growAll (endAssign y z) w).1 (growAll (endAssign y z) w).2) := by
    have h : routesOf (growAll (endAssign y z) w).1 (growAll (endAssign y z) w).2 = y := by
      simp only [routesOf,growAll,grow,endAssign,Prod.mk.eta]
    rw [responsePass,←Physical.admitted,pinRule k j hj,h]
    unfold Masks.ind
    split_ifs <;> simp_all
  have words (z : Ends n) :
      (avg fun w : Panels n => Masks.ind (deepAt j k n
        (growAll (endAssign y z) w).1 (growAll (endAssign y z) w).2)) =
      routeInside k j y * Masks.ind (terminalPass k y z) := by
    have h := allWords k j (fillBare (endAssign y z)) (by omega)
    simp_rw [changePanel] at h
    exact h.trans (routeSplit k j y z)
  rw [←marked_eq k j v y hj]
  simp_rw [eq,avgTimes,words]
  simp_rw [avgTimes,guardPrice,routeInside,byMasksEq,rollRate]

theorem pinMarked (hj : j ≤ 27) : pinCost j k v =
    Load.unitCap k * avg (markedRate k j v) := by
  rw [routePin k j hj,routePrice]
  exact congrArg (fun f => Load.unitCap k * avg f)
    (funext fun x => marked_eq k j v x hj)

#print axioms fixed_response
#print axioms pinMarked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
