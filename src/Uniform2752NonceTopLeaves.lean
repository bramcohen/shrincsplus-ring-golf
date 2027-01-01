import Uniform2752NonceTopCoeff

/-! Replay the complete physical HT3 leaves under the normalized hash. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)

open _root_.Alias29.U2754.Images
open _root_.Alias29.Images.FieldTree (coefsM grpCalls nGrps wirePrfHt seqM)
open _root_.Alias29.Images.Tree (seed128 htN)
open _root_.Alias29.Contest (hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList_cons queryList_bind)
open Uniform2752.CountScreen (layer)
attribute [local irreducible] Bank.book allTrees total
namespace TopReplay

variable (H : Hash) (r : RawTable) (lf : ℕ) (hf : lf < 412)
include hf in
theorem stepAnswer (c st : ℕ) (es : List Node) (x : Node)
    (hc : c < 22) (hs : st+1 < Top.width c) :
    evalWithAnswerFn H (hQuery (Top.stepQuery lf c st es x)) =
    evalWithAnswerFn (mixed r H) (hQuery (stepL 3 0 lf c st es x)) := by
  have tag := cls_step 3 0 lf c st es x (by decide) (by decide) hf hc
    (by rw [widthAt]; exact hs)
  rw [stepAt lf c st es x hc]
  change H (stepL 3 0 lf c st es x) = mixed r H (stepL 3 0 lf c st es x)
  rw [mixed,UpperWalk.mix,tag]
  rfl

include hf in
theorem chainEval (c : ℕ) (es : List Node) (hc : c < 22) :
    ∀ n st x, st+n < Top.width c →
      evalWithAnswerFn H (Top.chain lf c es st n x) =
      evalWithAnswerFn (mixed r H) (chainL 3 0 lf c es st n x) := by
  intro n
  induction n with
  | zero => intro st x _; rfl
  | succ n ih =>
    intro st x hs
    simp only [Top.chain,chainL,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rw [stepAnswer H r lf hf c st es x hc (by omega),ih (st+1) _ (by omega)]

include hf in
theorem chainsEval (co : List ℕ) :
    ∀ n c es, c+n ≤ 22 →
      evalWithAnswerFn H (Top.chains lf co n c es) =
      evalWithAnswerFn (mixed r H) (chainsLs 3 0 lf co n c es) := by
  intro n
  induction n with
  | zero => intro c es _; rfl
  | succ n ih =>
    intro c es hc
    have pos : 0 < Top.width c := by unfold Top.width; split <;> omega
    simp only [Top.chains,chainsLs,evalWithAnswerFn_bind,evalWithAnswerFn_pure,widthAt]
    rw [chainEval H r lf hf c es (by omega) _ 0 _ (by omega),ih (c+1) _ (by omega)]

variable {H r} {sk : SecretKey} (atC : CoeffAt sk r H)
include atC
theorem refreshEval (i : ℕ) (hi : i < 412) (co : List ℕ) :
    evalWithAnswerFn H (Top.refresh sk i co) =
      evalWithAnswerFn (mixed r H) (refreshL 0 3 0 i co) := by
  unfold Top.refresh refreshL
  split
  · exact groupEval atC (by change i/12 < 35; omega)
  · rfl

theorem walkEval : ∀ n i co, i+n ≤ 412 →
    evalWithAnswerFn H (Top.walk sk n i co) =
      evalWithAnswerFn (mixed r H) (walkL 0 3 0 n i co) := by
  intro n
  induction n with
  | zero => intro i co _; rfl
  | succ n ih =>
    intro i co hi
    simp only [Top.walk,walkL,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    have leaf (v : List ℕ) : evalWithAnswerFn H (Top.leafMarks i v) =
        evalWithAnswerFn (mixed r H) (leafL 3 0 i v) :=
      chainsEval H r i (by omega) v 22 0 [] le_rfl
    rw [refreshEval atC i (by omega) co,leaf,ih (i+1) _ (by omega)]

theorem leavesEval : evalWithAnswerFn H (Top.leaves sk) =
    evalWithAnswerFn (mixed r H) (layerLeaves 0 3 0) :=
  walkEval atC 412 0 [] le_rfl

#print axioms stepAnswer
#print axioms chainEval
#print axioms chainsEval
#print axioms refreshEval
#print axioms walkEval
#print axioms leavesEval


end TopReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
