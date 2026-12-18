import Uniform2754TransportBottomDriverOuterPhysicalCancellation
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Alias29.Contest
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
open Physical
attribute [local irreducible] trial
set_option linter.constructorNameAsVariable false
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
local notation "StepTape" => _root_.Uniform2754.Compiler.Tape (Q-2)

def surcharge (e : E × FibTab) (r : Starts) (H : DigTab) (T : Table) (d : StepTape) : ℚ :=
  if h : usable f then directDebit (originalScenes (f:=f) p) Q (fun e => (v e).applyAt)
    h (fun e => (p e).t) e.1 r T d e.2 H else 1
def clear (e : E × FibTab) (r : Starts) (H : DigTab) (T : Table) (d : StepTape) :=
  let δ := config ((p e.1).scene f).game
  let z := (v e.1).applyAt T
  ∃ h : usable f, ∀ m ∈ visited δ r H (Q-2) (direct z Q T d (sampled z) e.2),
    trial h (p e.1).t (fun i => combined e.2 H m (r m+i)) (2^26) (f.top,∅) 26 = 1
structure Execution (e : E × FibTab) (r : Starts) (H : DigTab) where
  sk : SecretKey
  oracle : Table → Hash
  valid : ∀ U, (plan v e).wins sk oracle U → ((plan v e).applyAt U).Valid sk oracle U
  compare : ∀ R k,
    let x := plan v e
    let S : Finset Table := chunk x.status R k
    let z := x.select R k
    let g := ((p e.1).scene f).game
    let c := z.observed Q g r H
    let ss := z.cells g r H
    ∀ T ∈ S, ∀ d : StepTape, ∀ W ∈ S, Coupled c ss T d W → ¬x.tag g r H T d →
      clear p f v e r H T d → x.wins sk oracle W →
      OutsideOK c ss T d sk (oracle W) ∧ ¬ Certified c ss Q sk oracle T d W
def supply (a : ∀ e r H, Execution p f v e r H) (e : E × FibTab) (r : Starts) (H : DigTab) :
    (plan v e).Inputs ((p e.1).scene f).game r H where
  sk := (a e r H).sk
  oracle := (a e r H).oracle
  valid := (a e r H).valid
  fee := surcharge p f v e r H
  nn T d := by
    unfold surcharge
    split
    · exact debit_ge _ _ _ _ _ _ _ _
    · exact zero_le_one
  compare := by
    intro R k
    have cmp := (a e r H).compare R k
    dsimp only at cmp ⊢
    generalize chunk (plan v e).status R k = S at cmp ⊢
    intro T t d W w cp n u
    refine cmp T t d W w cp n ?_
    unfold surcharge at u
    split at u
    · rename_i h
      exact ⟨h,clean h (p e.1).t (config ((p e.1).scene f).game) r (Q-2) (direct ((v e.1).applyAt T) Q T d (sampled ((v e.1).applyAt T))) e.2 H u⟩
    exact (lt_irrefl _ u).elim
#print axioms supply

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
