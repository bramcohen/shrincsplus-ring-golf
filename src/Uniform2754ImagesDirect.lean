import Uniform2754ImagesStreamBound
import Uniform2754ImagesLookup
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (Path VisitData)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (width Failure)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600

def rawSearch (c : Context) : Wire.Table := fun k => c ⟨physicalQuery k,included rfl⟩
def fullSearch (x : Input book) := complete book (fun _ => included rfl) x

theorem sameTape (s : Place) (fs : List Failure) (x : Input book) (b : Wire.Bases) :
    Wire.tape (width s) (owner s) b (Wire.zeroFill (view owner fs s (fullSearch x))) =
    Wire.tape (width s) (owner s) b (Wire.zeroFill (rawSearch x.1)) := by
  apply (Wire.searchReader (width s) (owner s) b).localRead
  intro k hk
  cases k with
  | inr => rfl
  | inl i =>
    have h : cell owner s i := hk
    change view owner fs s (fullSearch x) i = rawSearch x.1 i
    rw [view,if_pos (Or.inr h)]
    exact agree book (fun _ => included rfl) x h

variable (seed : BitVec 128) (e : Context) (u : Setup) (fallback : Path)
theorem directVisit (a : Answer) (s : Place) (fs : List Failure) (x : Input book) (f : Forest) :
    visit owner fs s (task seed e u fallback a s) (fullSearch x,f) =
    (task seed e u fallback a s).attempt false (rawSearch x.1) (path s f) := by
  have kept : Wire.Opening.relevant (width s) (owner s) (view owner fs s (fullSearch x)) =
      Wire.Opening.relevant (width s) (owner s) (rawSearch x.1) := by
    apply Wire.Opening.localized
    intro k hk
    have h : cell owner s k := hk
    rw [view,if_pos (Or.inr h)]
    exact agree book (fun _ => included rfl) x h
  simp only [visit,VisitData.attempt,VisitData.count,VisitData.failed,VisitData.path,
    Bool.false_eq_true,if_false,task,Wire.Opening.statefulVisit,Wire.Opening.statefulFail,Wire.Opening.stateAt,kept]

#print axioms directVisit
end
end Alias29.U2754.Images.Bank
