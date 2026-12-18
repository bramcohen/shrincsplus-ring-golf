import Uniform2754ImagesDirect
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (TopTable Path State Instructions)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (pick blocked)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600

variable (seed : BitVec 128) (e : Context) (u : Setup) (fallback : Path)
def instruction : Instructions Unit owner := ⟨u.mark,task seed e u fallback,fun _ _ _ _ => ()⟩

theorem step_same (c : Context) (x y : Wire.Table) (f : Forest) (h : State Unit)
    (j stay : ℕ) (future : State Unit → ℕ) (a : Answer) :
    stepCalls (instruction seed e u fallback) h j stay future a (fullSearch (c,x),f) =
    stepCalls (instruction seed e u fallback) h j stay future a (fullSearch (c,y),f) := by
  cases p : pick u.mark a with
  | none => simp only [stepCalls,instruction,p]
  | some s =>
    simp only [stepCalls,instruction,p,carried,directVisit]

theorem calls_same (c : Context) (x y : Wire.Table) (f : Forest) (h : State Unit)
    (n j : ℕ) (a : Fin n → Answer) :
    let d := fun (_ _ : ℕ) (_ : State Unit) => instruction seed e u fallback
    calls d n a j h (fullSearch (c,x),f) = calls d n a j h (fullSearch (c,y),f) := by
  dsimp only
  induction n generalizing j h with
  | zero => rfl
  | succ n ih =>
    simp only [calls,ih]
    exact congrArg (fun t => if j < 26 then 1+t else 0)
      (step_same seed e u fallback c x y f h j _ _ _)
#print axioms calls_same
end
end Alias29.U2754.Images.Bank
