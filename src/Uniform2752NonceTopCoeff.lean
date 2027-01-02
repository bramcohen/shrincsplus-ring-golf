import Uniform2752NonceTopStep

/-! Transport all top coefficient groups between installed and normalized tables. See NonceCount2752.md. -/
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

def mixed (r : RawTable) (H : Hash) := UpperWalk.mix (UpperWalk.rawRef r) H

def CoeffAt (sk : SecretKey) (r : RawTable) (H : Hash) :=
  ∀ b, H (request (seed128 sk) b) = scatter r b

theorem seedEq (sk : SecretKey) : seed128 sk = installationSeed sk := by
  apply BitVec.eq_of_toNat_eq
  rw [installationSeed_ok,seed128,BitVec.extractLsb'_toNat]
  have lt : sk.toNat / 2^128 < 2^128 := by have := sk.isLt; omega
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt lt]

variable {sk : SecretKey} {r : RawTable} {H : Hash} (atC : CoeffAt sk r H)
include atC

theorem groupWord {g j : ℕ} (hg : g < nGrps 3) (hj : j < grpCalls 3 g) :
    H (wirePrfHt 3 0 g j (seed128 sk)) =
      mixed r H (wirePrfHt 3 0 g j (seed128 0)) := by
  let b : Address := ⟨⟨3,⟨0,by decide⟩,⟨g,hg⟩⟩,⟨j,hj⟩⟩
  have off : cls (request (seed128 0) b) = none :=
    cls_prfL false 3 0 g j (seed128 0)
  change H (request (seed128 sk) b) = mixed r H (request (seed128 0) b)
  rw [atC,mixed,UpperWalk.mix,off]
  exact (UpperWalk.rawAt r b).symm

theorem groupSeq {g : ℕ} (hg : g < nGrps 3) :
    ∀ n j, j+n ≤ grpCalls 3 g →
    evalWithAnswerFn H (seqM (fun i => hQuery (wirePrfHt 3 0 g i (seed128 sk))) n j) =
    evalWithAnswerFn (mixed r H)
      (seqM (fun i => hQuery (wirePrfHt 3 0 g i (seed128 0))) n j) := by
  intro n
  induction n with
  | zero => intro j _; rfl
  | succ n ih =>
    intro j le
    simp only [seqM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    have eq : evalWithAnswerFn H (hQuery (wirePrfHt 3 0 g j (seed128 sk))) =
        evalWithAnswerFn (mixed r H) (hQuery (wirePrfHt 3 0 g j (seed128 0))) :=
      groupWord atC hg (by omega)
    rw [eq]
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,ih (j+1) (by omega)]

theorem groupEval {g : ℕ} (hg : g < nGrps 3) :
    evalWithAnswerFn H (coefsM (seed128 sk) 3 0 g) =
      evalWithAnswerFn (mixed r H) (coefsM (seed128 0) 3 0 g) := by
  unfold coefsM
  simp only [evalWithAnswerFn_bind,groupSeq atC hg (grpCalls 3 g) 0 (by omega),
    evalWithAnswerFn_pure]

#print axioms seedEq
#print axioms groupWord
#print axioms groupSeq
#print axioms groupEval


end TopReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
