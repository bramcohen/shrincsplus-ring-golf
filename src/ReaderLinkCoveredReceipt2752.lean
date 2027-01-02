import ReaderLinkInverseRows2752
import ReaderLinkAdmission2752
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


open _root_.Uniform2752.Reader.PaidCylinder (paid_record_with_trace seenMap)
open _root_.Uniform2752.GiveUp.LogRows (addr)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (stop rowIndex readTarget successPC)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (allowance)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (row)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.QueryFuel
  (Admitted onward traced)

theorem covered_receipt {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u before caller : MachineState} {y : ℕ}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (p : Place) (L : Layer) (t : Tri (layerNumber L).val)
    (c : Fin (newCT (layerNumber L).succ.val))
    (entry : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d u L y before caller)
    (same : addr (rowIndex L).val x.p = addr (rowIndex L).val p)
    (carry : readTarget caller = c.val) (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TaggedLeaf x.h L caller t)
    (hit : (treeRun x.h before L).1.pc = successPC L)
    (adm : Admitted x.h x.sk x.m before (allowance L)) :
    ∃ qs b, paidHit (D := domain a Q) p L t c (seenMap _ p L x.h qs) b ∧
      S.coveredRecord w i j (seenMap (domain a Q) p L x.h qs) ∧
      ∀ f : Fin (leaves (layerNumber L).val), row x.p L = f.val →
        readTarget (treeRun x.h before L).1 = (b f).val % newCT (layerNumber L).val := by
  obtain ⟨qs,b,_,ok,⟨s,z,n,m,pre,tr,room⟩,_,out⟩ :=
    paid_record_with_trace (bank a Q) p L t c launch entry same carry tag hit
  refine ⟨qs,b,ok,?_,out⟩
  intro q ans present
  unfold seenMap at present
  split_ifs at present with seen
  · have read := traced x.h (onward x.h adm pre room) tr seen
    rw [hash,sk] at read
    exact ⟨(congrFun hash q.val.val).symm.trans (Option.some.inj present), fun _ => ⟨x.m,read⟩⟩
  · cases present

#print axioms covered_receipt
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
