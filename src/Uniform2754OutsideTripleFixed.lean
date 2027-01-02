import Uniform2754OutsideTripleResidualCylinder
import Uniform2754OutsideTripleAudit
import Uniform2754OutsideTriplePhysicalPositive
import Uniform2754OutsideTriplePhysicalCarry
import Uniform2754OutsideTripleCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def outsideTests (j : ℕ) (m : Probe → Prop) :=
  ¬(∀ b,m (.early j b)) ∧
  (∀ i < j,∀ b,m (.early i b)) ∧
  (∀ i,j < i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
  (∀ i,m (.last i))

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)

theorem admissionOutside (hj : j ≤ 27) (v : Names n) :
    pins j k a r v ↔ outsideTests j (collect k j r a) ∧ ∀ h,assigned k j r v h (a h) := by
  rw [admission]
  constructor
  · rintro ⟨⟨_,miss,past,later,last,_⟩,u⟩
    exact ⟨⟨miss,past,fun i l => later i l.le,last⟩,u⟩
  rintro ⟨⟨miss,past,later,last⟩,u⟩
  let f := firstFrame k r j
  let p := Event.tapes k a
  have l : f.marker p (j+1) (far v.1) 0 (v.2 0) := (u _).1 rfl
  have m : f.marker p (j+1) 1 1 (v.2 1) := (u _).2.1 rfl
  have h : f.marker p (j+1) (near v.1) (size (near v.1)) (v.2 2) := (u _).2.2 rfl
  refine ⟨⟨by omega,miss,past,?_,last,(allBlocked k j r a).mpr ?_⟩,u⟩
  · intro i lo hi
    rcases lo.eq_or_lt with eq|lt
    · subst i
      apply (laterSome k _ r a le_rfl hi).mpr
      left
      rw [show 45-j = (43-j)+2 by omega]
      exact calendarJoined (s:=v.1) l m h _
    exact later i lt hi
  rw [min_eq_left (by omega : 11 ≤ 45-j)]
  exact calendarBlocked (s:=v.1) l m h

#print axioms admissionOutside
end

open Finset Contacts Batch
open scoped Classical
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
