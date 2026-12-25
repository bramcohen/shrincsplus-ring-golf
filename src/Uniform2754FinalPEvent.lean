import Uniform2754FinalEvent
import Uniform2754FinalPDraw
import Uniform2754DrawPBatch
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct

def gathered (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (j : Place) : Set Ticket :=
  {b | ∃ x ∈ xs, Draw2754P.read P x = (j,b)}
theorem collect_set (P : _root_.Alias29.U2754.DigestP.Point) (j : Place) (f : Set Ticket → ℚ)
    (xs : List Answer) (c : Place → ℕ) (H : Body c) :
    Draw2754P.collect P (fun _ h => f (members (h j))) xs c H =
      f (members (H j) ∪ gathered P xs j) := by
  induction xs generalizing c with
  | nil => simp [Draw2754P.collect,gathered]
  | cons x xs ih =>
    rw [Draw2754P.collect,ih,member_insert]
    apply congrArg f
    ext y
    simp only [Set.mem_union,gathered,Set.mem_ofPred_eq,List.mem_cons,Prod.ext_iff]
    split <;> grind
theorem collect_start (P : _root_.Alias29.U2754.DigestP.Point) (j : Place) (f : Set Ticket → ℚ)
    (xs : List Answer) :
    Draw2754P.collect P (fun _ h => f (members (h j))) xs (fun _ => 0) default = f (gathered P xs j) := by
  rw [collect_set]
  have e : ∀ b : Bucket 0, members b = ∅ := by intro b;ext x;simp [members]
  rw [e,Set.empty_union]
def event (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer) :=
  Event.onSet (Census.tier (Draw2754P.read P y).1) (gathered P xs (Draw2754P.read P y).1)
    (Draw2754P.read P y).2
theorem event_mono (P : _root_.Alias29.U2754.DigestP.Point) (xs ys : List Answer) (y : Answer)
    (h : ∀ x ∈ xs, x ∈ ys) (a : event P xs y) : event P ys y := by
  apply Event.set_mono _ _ _ a
  exact fun z ⟨t,m,e⟩ => ⟨t,h t m,e⟩

structure Input (P : _root_.Alias29.U2754.DigestP.Point) where
  t : _root_.Alias29.U2754.DigestP.Carry P
  oth : ProbComp Bool
  other : expectedValue oth (fun b => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (b = true)) ≤
    ENNReal.ofReal (Alt131.c:ℝ)
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
