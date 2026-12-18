import Uniform2754ImagesSearchCount
namespace Alias29.U2754.Images.Bank
open Uniform2754.Calls Uniform2754.Calls.Wire.Opening
open Uniform2754.Calls.Hypertree (VisitData Path firstStep)
open Uniform2754.Calls.Digest (width)
open Alias29.U2754.Digest (Answer Place)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 600
variable (seed : BitVec 128) (e : Context) (u : Setup) (fallback : Path) (a : Answer)
    (s : Place) (t : Wire.Table)

def searchAttempt (y : Path) :=
  let out := currentVisit seed e u a s t
  let n := fixedPrice (ht (width s)) + out.1.work + u.extra a s
  firstStep n out.2 ((program seed s e).run y)

theorem searchAttemptBound (old : Bool) (y : Path) :
    let d := (task seed e u fallback a s).attempt old t y
    let b := searchAttempt seed e u a s t (if old then (fallback.1,y.2) else y)
    b.retry = d.retry ∧ b.calls ≤ d.calls := by
  have c := searchCount seed e u fallback a s t old
  have f : (task seed e u fallback a s).failed old t =
      (currentVisit seed e u a s t).2 := by
    rw [current_eq]
    cases old <;> rfl
  dsimp only [VisitData.attempt,searchAttempt]
  rw [f]
  unfold firstStep
  split <;> exact ⟨rfl,Nat.add_le_add_right c _⟩
#print axioms searchAttemptBound
end
end Alias29.U2754.Images.Bank
