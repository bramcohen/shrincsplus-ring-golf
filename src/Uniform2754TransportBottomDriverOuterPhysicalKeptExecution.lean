import Uniform2754TransportBottomDriverOuterPhysicalKeptComparison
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
namespace Kept

open _root_.Alias29.Contest
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
open Physical
attribute [local irreducible] trial
set_option linter.constructorNameAsVariable false
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
local notation "StepTape" => _root_.Uniform2754.Compiler.Tape (Q-2)
structure Execution (e : E × FibTab) (r : Starts) (H : DigTab) where
  sk : SecretKey
  oracle : Table → Hash
  keep : Table → Prop
  valid : ∀ U, (plan v e).wins sk oracle U ∧ keep U → ((plan v e).applyAt U).Valid sk oracle U
  compare : ∀ R k,
    let x := plan v e
    let S : Finset Table := chunk x.status R k
    let z := x.select R k
    let g := ((p e.1).scene f).game
    let c := z.observed Q g r H
    let ss := z.cells g r H
    ∀ T ∈ S, ∀ d : StepTape, ∀ W ∈ S, Coupled c ss T d W → ¬x.tag g r H T d →
      clear p f v e r H T d → x.wins sk oracle W ∧ keep W →
      OutsideOK c ss T d sk (oracle W) ∧ ¬ Certified c ss Q sk oracle T d W
def supply (a : ∀ e r H, Execution p f v e r H) (e : E × FibTab) (r : Starts) (H : DigTab) :
    (plan v e).Retained ((p e.1).scene f).game r H where
  sk := (a e r H).sk
  oracle := (a e r H).oracle
  valid := (a e r H).valid
  keep := (a e r H).keep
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

open JointServices.Expense
variable {I K : Type} [Fintype I] (μ : Law I) (a : ∀ e r H, Execution p f v e r H)
    (s : Slots K (I × (Fin (Q-2) → _root_.Alias29.Shortage.Ans)) (Q-2))
    (amount : ℝ≥0∞) (h : usable f)
    (g : E → Starts → Table → Rows → ℚ)
def ready
    (nn : ∀ e r T u, 0 ≤ g e r T u)
    (cover : ∀ e r T, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAt p f v (supply p f v a) ((e,fib),r,H) T)
    (proof : s.Receipts μ amount (rawAverage ξ (originalScenes (f:=f) p) g)) :
    Environment ξ p f v (supply p f v a) amount (ENNReal.ofReal (JointServices.Expense.charge (Q-2):ℝ)) 0 h where
  g := g
  nf := nn
  rawLaw := s.transport μ proof
  cover := cover
  other := fun _ _ _ _ _ _ => 0
  pos := le_rfl
  rest := by intros; simp [expectedValue_const]
  due := by
    intro e r T d fib hf H hH
    change surcharge p f v (e,fib) r H T d ≤ _ + 0
    rw [surcharge,dif_pos h,add_zero]
#print axioms ready


end Kept
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
