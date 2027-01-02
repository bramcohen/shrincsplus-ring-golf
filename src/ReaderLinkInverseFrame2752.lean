import ReaderLinkInverse2752
import ReaderLinkBlockDirect2752
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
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
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Short2755.Windows (floorQ)
open LinkReadout
open Exposure
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752 (LeafAnswer)
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000



open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Run gridServiceP Nfree N0 N1 key)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past first_ask)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752 (images2752)

variable (w : {w // S.B.usable w}) (i j : Half)


open _root_.Alias29.Contest (extend)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (OnDraw scopeWalk)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (first_ask)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (rawScope)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)


open PoolReadout (secret)



open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp Cylinders)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (Place)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)


open _root_.Uniform2752.Reader.PlaceLayers (cls treesL)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau)
open _root_.Uniform2752.Reader.PM

def inverseAt : (domain a Q) → Ans :=
  Inverse.inverseTable (bank a Q) (PoolReadout.raw (S.readout.index (w.val,i,j)).1)
    (S.linkHash w i j) (S.tableAt w)

theorem chain_visible (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))
    (q : Query) (c : ℕ) (tag : cls q = some c) :
    S.linkHash w i j q = S.linkHash v k l q := by
  letI := S.memberTab
  have mem : q ∈ domain a Q := bank a Q (UpperWalk.bank (UpperWalk.step tag))
  have h := frame_visible (Q := Q) (Y := S.B) S.readout (w.val,i,j) (v.val,k,l) eq
    ⟨q,mem⟩ (by
      intro hu
      have tree : treeKind (classifyQuery q) := (mem_filter.mp hu).2.2
      have no := (direct_tree tree).2.2
      rw [tag] at no
      contradiction)
  simp only [lastTableAt,Draw.lastTable,dif_pos w.property,dif_pos v.property] at h
  exact h

theorem inverse_tau (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))
    (L n : ℕ) (hl : L < 4) (hn : n < treesL L) :
    tau (bank a Q) L n (S.inverseAt w i j) = tau (bank a Q) L n (S.inverseAt v k l) := by
  letI := S.memberTab
  have raw : PoolReadout.raw (S.readout.index (w.val,i,j)).1 =
      PoolReadout.raw (S.readout.index (v.val,k,l)).1 :=
    congrArg (fun e => PoolReadout.raw e.1) eq
  unfold inverseAt
  rw [raw]
  exact Inverse.same_tau _ _ _ _ _ _ (S.chain_visible w i j v k l eq) L n hl hn

theorem inverse_matched {p : Place} {L : Layer} {t : Tri (layerNumber L).val}
    {c : Fin (newCT (layerNumber L).succ.val)}
    {r : PaidCell (domain a Q) p L → Option Ans} {b : Opp (layerNumber L).val}
    (record : paidHit p L t c r b) :
    Cylinders.matchesBlock r (fun u => S.inverseAt w i j u.val) ↔
      Cylinders.matchesBlock r (fun u => S.tableAt w u.val) := by
  have same (u : PaidCell (domain a Q) p L) (x : Ans) (hit : r u = some x) :
      S.inverseAt w i j u.val = S.tableAt w u.val :=
    Inverse.at_direct _ _ _ _ _ (AtomStep.occupied_direct record hit)
  exact ⟨fun h u x hit => (same u x hit).symm.trans (h u x hit),
    fun h u x hit => (same u x hit).trans (h u x hit)⟩

#print axioms chain_visible
#print axioms inverse_tau
#print axioms inverse_matched
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
