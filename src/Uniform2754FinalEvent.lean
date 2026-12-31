import Uniform2754FinalBudget
import Uniform2754FinalRetry
import Uniform2754FinalClean
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
def collect (g : (c : Place → ℕ) → Body c → ℚ) :
    List Answer → (c : Place → ℕ) → Body c → ℚ
 | [],c,H => g c H
 | x::xs,c,H => collect g xs (tick c (Draw2754.read x).1) (insertAt c (Draw2754.read x).1 H (Draw2754.read x).2)
def gathered (xs : List Answer) (j : Place) : Set Ticket := {b | ∃ x ∈ xs, Draw2754.read x = (j,b)}
def event (xs : List Answer) (y : Answer) :=
 Event.onSet (Census.tier (Draw2754.read y).1) (gathered xs (Draw2754.read y).1) (Draw2754.read y).2
theorem event_mono (xs ys : List Answer) (y : Answer) (h : ∀ x ∈ xs, x ∈ ys)
  (a : event xs y) : event ys y := by
 apply Event.set_mono _ _ _ a
 exact fun z ⟨t,m,e⟩ => ⟨t,h t m,e⟩
structure Input where
 t : Carry
 oth : ProbComp Bool
 other : expectedValue oth (fun b => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (b = true)) ≤
  ENNReal.ofReal (Alt131.c:ℝ)
variable (a : SetData) (t : Carry)
theorem exists_live : Nonempty (live a t) := by
 by_contra h
 have z (d : Answer) : ¬good a t d = true :=
  fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
 have u := freq_pos a
 rw [←freq_eq a t] at u
 simp [z,umean] at u
def pass := good a t <$> Counter92.uniform Answer
def dist : ProbComp Answer :=
 letI := exists_live a t
 Subtype.val <$> Counter92.uniform (live a t)
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
