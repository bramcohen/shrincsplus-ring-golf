import Uniform2754ImagesSearchStep
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (TopTable Path State Instructions)
open Alias29.U2754.Digest (Answer Place)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
variable (seed : BitVec 128) (e : Context) (u : Setup) (c : Context) (f : Forest)

def readFrames : (n : ℕ) → (Fin n → Answer) → ℕ → State Unit → ℕ
  | 0,_,_,_ => 0
  | n+1,a,j,h => if j < 26 then
      1 + stepReads seed e u c f h j (readFrames n (Fin.tail a) j h)
        (fun b => readFrames n (Fin.tail a) (j+1) b) (a 0)
    else 0

theorem framesBound (fallback : Path) (n : ℕ) (a : Fin n → Answer) (j : ℕ) (h : State Unit) :
    readFrames seed e u c f n a j h ≤
    calls (fun _ _ _ => instruction seed e u fallback) n a j h (fullSearch (c,fun _ => 0),f) := by
  induction n generalizing j h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [readFrames,calls]
    split
    · exact Nat.add_le_add_left (stepReadsBound seed e u c f fallback h j _ _ _ _ _
        (ih (Fin.tail a) j h) (ih (Fin.tail a) (j+1))) _
    · exact le_rfl
#print axioms framesBound
end
end Alias29.U2754.Images.Bank
