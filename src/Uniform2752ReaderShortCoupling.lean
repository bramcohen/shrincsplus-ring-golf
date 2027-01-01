import Uniform2752ReaderShortBudget
import Uniform2752ReaderShortListsLog

/-! ReaderShortListsLog2752 §3. The open inputs are the nondraw flags
and ordered lists, the indexed fresh slots, and a padded permutation
covering failure by the join, remainder, repeat and bucket events.
UpperEvents and OwnerEvents specify the remaining local probability
estimates. No aggregate loss estimate is an input. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open ShrincsGolfCandidate.Match (pr)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Tape (n : ℕ) := Fin n → Ans

def allowance (l : ℕ) : ℝ := if l = 0 then 1 / 2^111 else 1 / 2^74

structure Bucket (l n : ℕ) where
  overflow : Tape n → Prop
  bound : pr overflow ≤ allowance l

variable {J : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J}

structure UpperInput (i : Fin 3) (sp : DrawSplit J) where
  output : Nondraw (i.val+1) sp.N
  slots : ℕ
  bucket : Bucket (i.val+1) slots
  events : UpperEvents i (Tape slots)
  coupling : Coupling (J → Ans) (Tape slots) (failsOn sp output) (events.event bucket.overflow)

structure OwnerInput (sp : DrawSplit J) where
  output : Nondraw 0 sp.N
  slots : ℕ
  bucket : Bucket 0 slots
  events : OwnerEvents (Tape slots)
  coupling : Coupling (J → Ans) (Tape slots) (failsOn sp output) (events.event bucket.overflow)

def UpperInput.lists {i : Fin 3} (u : UpperInput i sp) (c : Fin (newCT (i.val+1))) :
    Lists (i.val+1) sp :=
  active c u.output (u.coupling.bound.trans (u.events.bound (by
    simpa [allowance] using u.bucket.bound)))

def OwnerInput.lists (u : OwnerInput sp) (c : Fin (newCT 0)) : Lists 0 sp :=
  active c u.output (u.coupling.bound.trans (u.events.bound (by
    simpa [allowance] using u.bucket.bound)))

end
end Uniform2752.Reuse.Mask.LogRows
