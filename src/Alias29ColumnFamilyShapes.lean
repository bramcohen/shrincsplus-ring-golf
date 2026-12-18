import Alias29ColumnFamilyCheck
import Alias29ColumnProfile
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
def model (i : Nat) := if i < 3 then htShape i else ftsShape i
def readyTree : Tr → Bool
  | .tip _ => true
  | .join _ n l r => 0 < n && 0 < l.cap && l.cap == r.cap && readyTree l && readyTree r
theorem wf (t : Tr) (e : readyTree t = true) : WFt t := by
  induction t with
  | tip => exact trivial
  | join b n l r hl hr =>
    simp only [readyTree,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    rw [WFt]
    exact ⟨e.1.1.1.1,e.1.1.1.2,e.1.1.2,hl e.1.2,hr e.2⟩
theorem treeFacts {i : Nat} (h : i < 7) (nt : i ≠ 3) :
    shp (model i) = tr i ∧ WFt (model i) ∧ Replay.branch (model i) = true := by
  refine ⟨Replay.compatible_shape _ _ ?_,wf _ ?_,?_⟩ <;>
    interval_cases i <;> first | contradiction | decide +kernel
#print axioms treeFacts
end
end Alias29.Shortage.Keys.Family
