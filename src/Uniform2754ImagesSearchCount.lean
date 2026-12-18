import Uniform2754ImagesStateAgreement
import Uniform2754ImagesMergeBill
import Uniform2754ImagesPrice
namespace Alias29.U2754.Images.Bank
open Uniform2754.Calls Uniform2754.Calls.Wire.Opening
open Uniform2754.Calls.Hypertree (VisitData Path)
open Uniform2754.Calls.Digest (width)
open Alias29.U2754.Digest (Answer Place)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 600
variable (seed : BitVec 128) (e : Context) (u : Setup) (fallback : Path) (a : Answer)
    (s : Place) (t : Wire.Table)

def localReads :=
  let b := u.bases a s
  let r := bottom seed s e
  searchReads t (width s) (owner s) b (physicalOutcome (width s) (owner s) b r t).1

def currentVisit :=
  tally (width s) (owner s) (u.bases a s) (bottom seed s e) (relevant (width s) (owner s) t)

theorem current_eq :
    currentVisit seed e u a s t = stateAt (width s) (owner s) (fun _ => u.bases a s) (fun _ => bottom seed s e) t := by
  rw [currentVisit,tally_eq]
  rfl

theorem searchCount (old : Bool) :
    fixedPrice (ht (width s)) + (currentVisit seed e u a s t).1.work + u.extra a s ≤
      (task seed e u fallback a s).count old t := by
  rw [current_eq]
  let v := (stateAt (width s) (owner s) (fun _ => u.bases a s) (fun _ => bottom seed s e) t).1
  have base : v.base.calls.length = fixedPrice (ht (width s)) := by
    rw [fullPrice]
    exact statefulBase (width s) (owner s) (fun _ => u.bases a s) (fun _ => bottom seed s e) t
  have z : (task seed e u fallback a s).count old t = v.calls + u.extra a s := by
    cases old <;> rfl
  rw [z,Visit.calls,base]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _
#print axioms searchCount
end
end Alias29.U2754.Images.Bank
