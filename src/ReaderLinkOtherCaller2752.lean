import ReaderLinkOtherTarget2752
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


def calledOn (s : Tail) (q : Query) :=
  ∃ (x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid) (d u start o : MachineState),
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u ∧ x.h = S.finalHash w i j ∧ x.sk = key i j ∧
    ((x.p.2.2.2 = s.2 ∧ _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d u .ht2 0 start o ∧ q ∈ callerReads x.h .ht2 o) ∨
      (x.p.2.2 = s ∧ Chain x d u .ht1 start ∧
        _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d u .ht1 (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x .ht1) start o ∧ q ∈ callerReads x.h .ht1 o))

theorem other_caller {s : Tail}
    (upper : S.topCover w i j s.2) (lower : S.suffixCover w i j s)
    (p : Packet) (a₀ : Ans) (valid : treeAddr p.layer.val p.tree.toNat ≠ none)
    {q : Query} (origin : S.calledOn w i j s q) :
    let R := S.inverseRecords w i j
    (q = p.query → R.slot p = some p.query ∧ S.finalHash w i j p.query = R.W p.query) ∧
    (q = p.repeatQuery a₀ → ∃ k, R.slot p = some k ∧ step k (R.W k) = some (p.repeatQuery a₀)) := by
  intro R
  obtain ⟨x,d,u,start,o,launch,hash,sk,which⟩ := origin
  rcases which with ⟨same,entry,mem⟩ | ⟨same,chain,entry,mem⟩
  · rw [← same] at upper
    obtain ⟨c,r,b,tag,ok,cov⟩ := upper
    have stores := AtomStep.stores_top (bank a Q) input (S.inverseAt w i j) R rfl rfl
      x.p.2.2.2 _ c r b tag ok (S.covered_match w i j w i j rfl ok cov)
    have pair := AtomStep.caller_pair (bank a Q) stores ok launch entry rfl
      (S.other_top_target w i j launch hash sk entry tag)
      (S.inverse_builder w i j launch hash sk entry) (S.other_match w i j hash cov) p a₀ valid
    constructor
    · intro eq
      rw [← hash]
      exact pair.1 (eq ▸ mem)
    · intro eq
      exact pair.2 (eq ▸ mem)
  · rw [← same] at upper lower
    obtain ⟨c,r,b,tag,ok,cov⟩ := lower
    have stores := AtomStep.stores_suffix (bank a Q) input (S.inverseAt w i j) R rfl rfl
      x.p.2.2 _ c r b tag ok (S.covered_match w i j w i j rfl ok cov)
    have pair := AtomStep.caller_pair (bank a Q) stores ok launch entry rfl
      (S.other_suffix_target w i j launch hash sk upper chain entry tag)
      (S.inverse_builder w i j launch hash sk entry) (S.other_match w i j hash cov) p a₀ valid
    constructor
    · intro eq
      rw [← hash]
      exact pair.1 (eq ▸ mem)
    · intro eq
      exact pair.2 (eq ▸ mem)

#print axioms other_caller
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
