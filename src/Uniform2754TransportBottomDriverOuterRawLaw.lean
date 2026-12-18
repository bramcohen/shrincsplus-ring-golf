import Uniform2754TransportBottomDriverOuterOverlay
import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 1500
set_option exponentiation.threshold 550
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open _root_.Alias29.Contest ShrincsGolf
attribute [local irreducible] frame msg


def joined (dec : BitVec 256 → Option Answer) : ProbComp Rows :=
  SF dec >>= fun fib => ST dec >>= fun H => pure (combined fib H)
theorem real_ev {X : Type} {p q : ProbComp X} (e : 𝒮[p] = 𝒮[q]) (f : X → ℝ≥0∞) :
    expectedValue p f = expectedValue q f := by
  apply expectedValue_congr
  intro x
  rw [←probOutput_evalSPMF,e,probOutput_evalSPMF]
theorem joined_ev (D : Finset Query) (a : Message × Salt ≃ ↥D)
    (index : ∀ m r, frame (a (m,r)).val = some (r,m)) (dec : BitVec 256 → Option Answer) (f : Rows → ℝ≥0∞) :
    expectedValue (joined dec) f = expectedValue (tableDraw D) (fun x => f (mapRows a x)) := by
  have same (g h : Hash) (e : ∀ q ∈ D, g q = h q) : readWith D a g = readWith D a h := by
    funext m r
    rw [readWith,readWith,e _ (a (m,r)).2]
  have hh := hash_split dec D (fun g => pure (readWith D a g))
    (fun g h e => by rw [same g h e])
  have eq := real_ev hh f
  simp only [expectedValue_bind,expectedValue_pure,raw_read,combined_read D a index] at eq
  rw [eq,expectedValue_const (by simp)]
  simp only [joined,expectedValue_bind,expectedValue_pure]
theorem raw_ev_at (D : Finset Query) (a : Message × Salt ≃ ↥D)
    (index : ∀ m r, frame (a (m,r)).val = some (r,m)) (dec : BitVec 256 → Option Answer) (f : Rows → ℚ) (nn : ∀ g, 0 ≤ f g) :
    expectedValue (joined dec) (fun g => ENNReal.ofReal (f g:ℝ)) =
      ENNReal.ofReal (umean Rows f:ℝ) := by
  rw [joined_ev D a index,Experiment.tableMean D (fun x => f (mapRows a x)) (fun _ => nn _),umean_equiv]
theorem raw_ev (dec : BitVec 256 → Option Answer) (f : Rows → ℚ) (nn : ∀ g, 0 ≤ f g) :
    expectedValue (joined dec) (fun g => ENNReal.ofReal (f g:ℝ)) =
      ENNReal.ofReal (umean Rows f:ℝ) :=
  raw_ev_at frames address (fun m r => frame_msg r m) dec f nn
#print axioms raw_ev

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
