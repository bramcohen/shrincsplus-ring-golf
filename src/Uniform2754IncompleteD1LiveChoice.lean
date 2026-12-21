import Uniform2754IncompleteD1ChoiceData
import Uniform2754IncompleteD1LiveFrame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}
variable (h : LiveFrame k j z t u) (a : TurnCase q)
variable {x : Ticket} {y : Fin q → Ticket} {b : Trace q j.val}

theorem dormantDummy {H : Ticket → Prop} {d fee : ℕ}
    (ready : Dormant k (dummy x.1) j.val H d fee) : Dormant k x j.val H d fee := by
  cases ready with
  | virgin eq => exact .virgin eq
  | released rel paid => exact .released rel paid

theorem LiveFrame.eligible (le : t ≤ j.val)
    (hit : caseDemand h.view (classBill k j q z) a x y b) :
    accepted h.view a (classBill k j q z) h.dates x y b := by
  obtain ⟨fund,act,wait,dates⟩ := h.paid x y b hit.1 hit.2.1
  obtain ⟨pend,kept,mode,busyEq,_⟩ := turnFacts h.view act wait hit.2.2
  have law : validRoute (j:=j) k (x.1,fun i => (y i).1,b) := (rawPositive hit.1).1
  have legal : LateCount.Full.Alive.Prefix.Legal k x y b :=
    ⟨law.single,law.double,law.idle,law.last⟩
  have center := h.view.size.trans (congrArg Finset.card act)
  unfold accepted busySet
  rw [kept,mode,busyEq,dates]
  refine availableHit _ legal le pend center (H:=u.H) ?_ (fun v hv => ⟨hit,hv⟩)
  intro i off
  exact ⟨h.funds.fee i,dormantDummy (j:=j) (fund.stored i off).1,hit.2.1.2.1 i⟩

#print axioms LiveFrame.eligible
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
