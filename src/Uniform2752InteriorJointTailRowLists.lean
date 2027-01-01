import Uniform2752InteriorJointTailPayment
import Uniform2752InteriorJointTailStep
import Uniform2752InteriorJointMaskTotal
import Uniform2752InteriorBandEntryFit

/-! JointTailRowLists2752. The mask-count bounds behind the tail row payment
(`M14`, `Uniform2752InteriorJointTailRowPay`).

Hypotheses: none. Every statement is unconditional.

- `allowed_le`: masking out the masks that miss the required bit lowers the sum.
- `getD_le_sum`: one entry of a natural list is at most its sum.
- `allowed_mass`: the allowed survivor counts of one exit count sum to at most
  `radix^(c+m+forced+1)` times the tail polynomial coefficient (`tailLaw`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.TailRowLists
open Uniform2752InteriorBandCore Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The survivor counts with the masks that miss `req` set to zero. -/
def allowed (fs : List Nat) (req : Nat) : List Nat :=
  if req = 0 then fs else fs.zipIdx.map fun p => if p.2 &&& req = 0 then 0 else p.1

theorem zipIdx_le (fs : List Nat) (req : Nat) :
    ∀ k : Nat, ((fs.zipIdx k).map fun p => if p.2 &&& req = 0 then 0 else p.1).sum ≤ fs.sum := by
  induction fs with
  | nil => intro k; simp
  | cons a t ih =>
    intro k
    have r := ih (k + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    split <;> omega

theorem allowed_le (fs : List Nat) (req : Nat) : (allowed fs req).sum ≤ fs.sum := by
  unfold allowed
  split
  · exact le_rfl
  · exact zipIdx_le fs req 0

theorem getD_le_sum : ∀ (l : List Nat) (i : Nat), l.getD i 0 ≤ l.sum
  | [], _ => by simp
  | a :: t, 0 => by simp
  | a :: t, i + 1 => by
    have := getD_le_sum t i
    simp only [List.getD_cons_succ, List.sum_cons]
    omega

theorem allowed_mass (M : MaskIn) (b c m h req : Nat) (hf : M.force ≤ 4) :
    (allowed (Exact.tab (Exact.mass (Exact.counts h ((List.finRange (radix b)).flatMap fun a =>
      block M (rankToken b a) 1 c m)) 15)) req).sum ≤
      radix b ^ (c + m + forced M + 1) * (tailPoly M c m).getD h 0 := by
  refine (allowed_le _ _).trans (le_of_eq ?_)
  rw [conserve, tailLaw M b c m h hf]

#print axioms allowed_mass
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.TailRowLists
