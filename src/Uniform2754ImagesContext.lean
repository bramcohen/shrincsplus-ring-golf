import Uniform2754ImagesCondition
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

def publicInput (q : Query) := ¬ upperDomain q ∧ ∀ k : Used,physicalQuery k.val ≠ q
abbrev Context := ↥book → BitVec 256
def context (x : Input book) : Context :=
  fun q => if publicInput q.val then x.1 q else 0

def fields (seed : BitVec 128) := expose book seed
  (fun t j => included (only_one t j)) (fun _ => included rfl)

theorem average (seed : BitVec 128) (F : Context → Exposed → ℝ) :
    (𝔼 x,F (context x) (fields seed x)) = 𝔼 x, 𝔼 w,F (context x) w := by
  refine condition book seed (fun t j => included (only_one t j)) (fun _ => included rfl)
    (fun _ => included rfl) context ?_ ?_ F
  · intro x z
    funext q
    unfold context
    split
    next h => exact off _ _ _ _ h.1
    rfl
  · intro x y
    funext q
    unfold context
    split
    next h => exact renew_off _ _ _ _ _ h.2
    rfl
#print axioms average
end
end Alias29.U2754.Images.Bank
