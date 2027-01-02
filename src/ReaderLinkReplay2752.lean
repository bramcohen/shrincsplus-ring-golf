import ReaderLinkSeen2752
import Uniform2752NonceScope

/-! Domain-restricted replay supplies actual endpoint agreement. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PhysicalTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind Run)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past)
open Exposure

variable (w : {w // S.B.usable w}) (i j : Half)


open _root_.Alias29.Contest (extend)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (OnDraw scopeWalk)

theorem history_of_replay (ag : S.linkReplay w i j) : S.historyAgreement w i j := by
  letI := S.memberTab
  let t := runTrial S.rows Q (sites a Q) S.back (trials a Q) (w.val,i,j)
  have onGrid : OnDraw t S.B w i j :=
    SignedRow.grid S.rows Q (sites a Q) S.back w i j (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back w i j)
  have same : ∀ q ∈ domain a Q, S.linkHash w i j q = t.h q := by
    intro q mem
    rw [onGrid.hash,Draw.lastTable,dif_pos w.property]
    simp only [extend,dif_pos mem]
    rfl
  have walk := (scopeWalk t same onGrid.domain (Q-6)).1
  have eq : real programs t.sk t.h t.p t.tree (Q-6) =
      Run (S.linkService w) (S.B.tree w) (S.B.labels w) (Q-6) := by
    rw [← walk,onGrid.seed,onGrid.service,onGrid.tree]
    exact ag (Q-6) le_rfl
  exact congrArg (fun s => s.1.2) eq.symm

theorem replay_exterior (ag : S.linkReplay w i j) {q : Query}
    (seen : S.linkSeen w i j q) (mem : S.exteriorCell w i j q) :
    ∃ k, S.exteriorRead w.val i j k q (S.linkHash w i j q) :=
  S.seen_exterior w i j (S.history_of_replay w i j ag) seen mem

#print axioms history_of_replay
#print axioms replay_exterior
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
