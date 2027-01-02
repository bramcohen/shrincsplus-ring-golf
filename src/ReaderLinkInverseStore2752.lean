import ReaderLinkInverseRows2752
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
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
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


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Short2755.Windows (floorQ)
open LinkReadout
open Exposure
open _root_.Alias29.U2752.Verifier.Leaf (Packet)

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


open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)


open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (topCell_direct)
open _root_.Uniform2752.Asked (calls)
open _root_.Uniform2752.Reuse.Mask.LogRows (scanInput rec3 J_HT3 top Step)
open RiscvZkvm.Rv64


open _root_.Uniform2752.Reader.PaidCylinder (paidCylinders PaidTerminalNode stored_node_top stored_node_suffix)
open _root_.Uniform2752.Reuse.Mask.LogRows (suffix leaves)
open Short2755.Primary.RootGame.FitsCert (Tail)

variable (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))


include eq in
theorem top_support {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u)
    (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j) (z : Fin 412)
    {t : Tri 2} {c : Fin (newCT 3)}
    {r : PaidCell (domain a Q) (0,0,0,z) .ht2 → Option Ans} {b : Opp 2}
    (tag : (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) z (S.inverseAt w i j) =
      some (z,t,c))
    (ok : paidHit (0,0,0,z) .ht2 t c r b) (cov : S.coveredRecord w i j r) :
    AtomStep.Stores (S.inverseRecords v k l) (0,0,0,z) .ht2 t r ∧
      ∀ (f : Fin (leaves 2)) (n : BitVec 129), PaidTerminalNode (0,0,0,z) .ht2 t c r b f n →
        (S.inverseRecords v k l).node 2 z.val f.val = some n := by
  have other := (S.inverse_top_tag w i j v k l eq launch hash sk z).symm.trans tag
  have mat := S.covered_match w i j v k l eq ok cov
  exact ⟨AtomStep.stores_top (bank a Q) input (S.inverseAt v k l) (S.inverseRecords v k l)
    rfl rfl z t c r b other ok mat,
    fun _ _ term => stored_node_top (bank a Q) input _ z t c r b other term mat⟩

include eq in
theorem suffix_support {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u)
    (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j) (s : Tail)
    {t : Tri 2} {c : Fin (newCT 3)}
    {r : PaidCell (domain a Q) (0,0,0,s.2) .ht2 → Option Ans} {b : Opp 2}
    (tag : (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s.2 (S.inverseAt w i j) =
      some (s.2,t,c))
    (ok : paidHit (0,0,0,s.2) .ht2 t c r b) (cov : S.coveredRecord w i j r)
    {t₁ : Tri 1} {c₁ : Fin (newCT 2)}
    {r₁ : PaidCell (domain a Q) (0,0,s) .ht1 → Option Ans} {b₁ : Opp 1}
    (tag₁ : (suffix (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s (S.inverseAt w i j) =
      some (s,t₁,c₁))
    (ok₁ : paidHit (0,0,s) .ht1 t₁ c₁ r₁ b₁) (cov₁ : S.coveredRecord w i j r₁) :
    AtomStep.Stores (S.inverseRecords v k l) (0,0,s) .ht1 t₁ r₁ ∧
      ∀ (f : Fin (leaves 1)) (n : BitVec 129), PaidTerminalNode (0,0,s) .ht1 t₁ c₁ r₁ b₁ f n →
        (S.inverseRecords v k l).node 1 (s.1.val + 512*s.2.val) f.val = some n := by
  have other := (S.inverse_suffix_tag w i j v k l eq launch hash sk s tag ok cov).symm.trans tag₁
  have mat := S.covered_match w i j v k l eq ok₁ cov₁
  exact ⟨AtomStep.stores_suffix (bank a Q) input (S.inverseAt v k l) (S.inverseRecords v k l)
    rfl rfl s t₁ c₁ r₁ b₁ other ok₁ mat,
    fun _ _ term => stored_node_suffix (bank a Q) input _ s t₁ c₁ r₁ b₁ other term mat⟩

#print axioms top_support
#print axioms suffix_support
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
