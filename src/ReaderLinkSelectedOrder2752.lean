import ReaderLinkObservedOrder2752
import ReaderLinkReportNode2752
import SignLogRetainedOrder2752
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key)
open _root_.Alias29.Contest (machinePrograms)

open RiscvZkvm.Rv64 ShrincsGolf.Riscv
set_option synthInstance.maxSize 35000
variable (w : {w // S.B.usable w}) (i j : Half)
open _root_.Uniform2752.Reader.PlaceLayers (treesL)
open _root_.Uniform2752.Reuse.Mask.LogRows (tau top Step rec3 Tri Cylinders Opp scanInput)
open _root_.Uniform2752.Reader.PM
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open _root_.Uniform2752.Reader.PaidCylinder (PaidCell paidHit)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (Place)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Alias29.Shortage (Ans)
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

open _root_.Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (tau_shift_eq_reference)
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot.PhysicalTerminal (taggedLeaf_of_builder)
open _root_.Uniform2752.Reuse.Mask.LogRows (top_covers outCarry)

open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Chain Search RingCut)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.QueryFuel
  (chain_admitted)


open LinkReadout
open Exposure
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Uniform2752.Reader.PaidCylinder (RowAgreement agree_top agree_suffix)


open _root_.Uniform2752.Reader.PaidCylinder (callerReads)
open _root_.Uniform2752.Reuse.Mask (treeAddr)




open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind)


open _root_.Alias29.U2752.MaskClasses (row2752 kindRow htOfKind)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)

open _root_.Uniform2752.Reader.PaidCylinder (reportNode leaf_node_of_low)

open _root_.Alias29.U2752.Signer.Scan.Attached (lower)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (Picked)

theorem report_low (L : Layer) (f : ℕ) (ps : _root_.Alias29.U2752.Signer.Scan.Lower.Pairs) (z : MachineState)
    (p : Packet) (b : Ans)
    (eq : (_root_.Alias29.U2752.LeafAnswer.node p.layer b).extractLsb' 0 128 =
      _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.packCell z (_root_.Alias29.U2752.Signer.Scan.Lower.chosen (lower L) f 0 ps)) :
    reportNode L f ps z = _root_.Alias29.U2752.LeafAnswer.node p.layer b := by
  let t := _root_.Alias29.U2752.Signer.Scan.Lower.chosen (lower L) f 0 ps
  have lo := congrArg BitVec.toNat eq
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero] at lo
  have val : _root_.Alias29.U2752.Signer.Scan.HT3.value (z.getMem t) (z.getMem (t+8)) = (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.packCell z t).toNat := by
    rw [_root_.Alias29.U2752.Signer.Scan.HT3.value,_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.packCell,BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (z.getMem t).isLt,Nat.shiftLeft_eq,Nat.add_comm]
  change BitVec.ofNat 129 (_root_.Alias29.U2752.Signer.Scan.HT3.value (z.getMem t) (z.getMem (t+8))) = _
  rw [val]
  exact leaf_node_of_low p.layer b (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.packCell z t).toFin lo

theorem selected_order {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u before caller stopAt : MachineState}
    {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes} {L : Layer}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (chain : Chain x d u L before)
    (search : Search x d u L (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x L) before caller stopAt)
    (one : stopAt.getReg .x10 = 1)
    {z : MachineState} (cut : RingCut x d u z) (upper : L ≠ .ht0)
    {pairs : _root_.Alias29.U2752.Signer.Scan.Lower.Pairs} (pick : Picked x.p L pairs stopAt)
    (ag : S.linkReplay w i j) (off : ¬ S.inverseL w.val i j)
    (p : Packet) (a₀ b₀ : Ans)
    (layer : p.layer.val = (layerNumber L).val) (tree : p.tree.toNat = treeNumber x.p L)
    (leaf : p.leaf % 4096 = row x.p L)
    (seen₁ : S.linkSeen w i j p.query) (ans₁ : S.linkHash w i j p.query = a₀)
    (seen₂ : S.linkSeen w i j (p.repeatQuery a₀)) (ans₂ : S.linkHash w i j (p.repeatQuery a₀) = b₀)
    (low : (_root_.Alias29.U2752.LeafAnswer.node p.layer b₀).extractLsb' 0 128 =
      _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.packCell stopAt (_root_.Alias29.U2752.Signer.Scan.Lower.chosen (lower L) (row x.p L) 0 pairs)) :
    ((S.inverseRecords w i j).slot p = some p.query ∧ a₀ = (S.inverseRecords w i j).W p.query) ∨
      ∃ k m, k < m ∧ S.exteriorRead w.val i j k p.query a₀ ∧
        S.exteriorRead w.val i j m (p.repeatQuery a₀) b₀ := by


  refine S.observed_order w i j launch hash sk out past cut ag off p a₀ b₀ ?_ seen₁ ans₁ seen₂ ans₂ ?_
  · cases L with
    | ht0 => exact absurd rfl upper
    | ht2 => exact .inl ⟨layer,tree⟩
    | ht1 => exact .inr ⟨layer,tree⟩
  · rw [layer,tree,leaf,S.issued_report_node w i j launch hash sk out past chain search one cut upper pick,
      report_low L (row x.p L) pairs stopAt p b₀ low]

#print axioms report_low
#print axioms selected_order
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
