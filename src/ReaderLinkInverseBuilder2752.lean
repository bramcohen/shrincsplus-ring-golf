import ReaderLinkCoveredReceipt2752
import ReaderLinkArrived2752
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
open _root_.Uniform2752.Reuse.Mask.LogRows (tau top Step rec3 Opp scanInput)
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

theorem inverse_target {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u : MachineState}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j) :
    ∃ b : Opp 3, rec3 (bank a Q) (paidBase (bank a Q) input) (S.inverseAt w i j) = some b ∧
      readTarget u = (outCarry 3 (by decide) b x.p.2.2.2).val := by
  let y := S.inverseAt w i j
  have tag : inputLeaves x.h x.sk = scanInput (tau (bank a Q) 3 0 y) := by
    rw [hash,sk]
    exact S.actual_input w i j
  obtain ⟨b,sel,carry⟩ := top_covers (bank a Q) _ launch tag (fun j => y j.val) (by
    intro z seen
    rw [← tag,hash,sk] at seen
    rw [hash]
    exact S.inverse_scan_word w i j w i j rfl z seen)
  exact ⟨b,sel,carry⟩

theorem inverse_builder {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u before caller : MachineState}
    {L : Layer} {n : ℕ}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (entry : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d u L n before caller) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TaggedLeaf x.h L caller (tau (bank a Q) (layerNumber L).val (treeNumber x.p L)
      (S.inverseAt w i j)) := by
  letI := S.memberTab
  let r := PoolReadout.raw (S.readout.index (w.val,i,j)).1
  have coeff : TopReplay.CoeffAt x.sk r x.h := by
    rw [hash,sk]
    unfold r
    rw [← memberRaw S.rows Q (sites a Q) S.back S.readout (w.val,i,j) w.property]
    exact installedCoeff S.rows Q (sites a Q) S.back w i j
  obtain ⟨seed,tree,bound⟩ := entry.builderInputs
  obtain ⟨v,bs,_,build,_⟩ := entry.commonBuild launch x.h
  have sch : TopReplay.Scheduled r x.h x.h := fun _ _ _ _ => rfl
  have physical := taggedLeaf_of_builder a Q (UpperWalk.undo r x.h (domain a Q))
    (fun _ => 0) build seed coeff sch (by rw [tree]; exact bound) (fun _ _ => rfl)
  have hl : (layerNumber L).val < 4 := (layerNumber L).isLt.trans (by decide)
  have hn : treeNumber x.p L < treesL (layerNumber L).val := by cases L <;> exact bound
  rw [tree,tau_shift_eq_reference a Q _ _ _ _ hl] at physical
  have eq := Inverse.same_tau (bank a Q) r x.h (S.linkHash w i j)
    (S.tableAt w) (S.tableAt w) (by
      intro q k tag
      rw [hash]
      exact S.final_cell w i j ⟨q,bank a Q (UpperWalk.bank (UpperWalk.step tag))⟩)
    _ _ hl hn
  change _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TaggedLeaf x.h L caller (tau (bank a Q) (layerNumber L).val (treeNumber x.p L)
    (Inverse.inverseTable (bank a Q) r
    (S.linkHash w i j) (S.tableAt w)))
  rw [← eq]
  have vec := funext fun f => funext fun z =>
    Inverse.at_endpoint (bank a Q) r x.h (S.tableAt w) _ _ hl hn f z
  rw [vec]
  exact physical

#print axioms inverse_target
#print axioms inverse_builder
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
