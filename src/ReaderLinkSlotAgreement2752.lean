import ReaderLinkInverseCascade2752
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

open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Chain Search RingCut)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.QueryFuel
  (chain_admitted)


open LinkReadout
open Exposure
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Uniform2752.Reader.PaidCylinder (RowAgreement agree_top agree_suffix)

theorem issued_agreement (v : {v // S.B.usable v}) (k l : Half)
    (eq : fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j) =
      fullFrame (Q := Q) (Y := S.B) S.readout (v.val,k,l))
    {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u z : MachineState} {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (cut : RingCut x d u z) :
    RowAgreement (bank a Q) input (S.inverseAt w i j) (S.inverseAt v k l) 2 x.p.2.2.2.val ∧
    RowAgreement (bank a Q) input (S.inverseAt w i j) (S.inverseAt v k l) 1
      (x.p.2.2.1.val + 512*x.p.2.2.2.val) := by
  obtain ⟨c₂,r₂,b₂,c₁,r₁,b₁,tag₂,ok₂,cov₂,tag₁,ok₁,cov₁⟩ :=
    S.issued_cascade w i j launch hash sk out past cut
  have other₂ := (S.inverse_top_tag w i j v k l eq launch hash sk x.p.2.2.2).symm.trans tag₂
  have other₁ := (S.inverse_suffix_tag w i j v k l eq launch hash sk x.p.2.2
    tag₂ ok₂ cov₂).symm.trans tag₁
  exact ⟨agree_top (bank a Q) input _ _ x.p.2.2.2 _ c₂ r₂ b₂ tag₂ other₂ ok₂
    (S.covered_match w i j w i j rfl ok₂ cov₂) (S.covered_match w i j v k l eq ok₂ cov₂),
    agree_suffix (bank a Q) input _ _ x.p.2.2 _ c₁ r₁ b₁ tag₁ other₁ ok₁
    (S.covered_match w i j w i j rfl ok₁ cov₁) (S.covered_match w i j v k l eq ok₁ cov₁)⟩

theorem issued_candidate {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u z : MachineState}
    {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (cut : RingCut x d u z)
    (p : Packet)
    (rowP : (p.layer.val = 2 ∧ p.tree.toNat = x.p.2.2.2.val) ∨
      (p.layer.val = 1 ∧ p.tree.toNat = x.p.2.2.1.val + 512*x.p.2.2.2.val))
    (R : Records) (mem : candidate (Q := Q) (Y := S.B) S.readout S.inverseRecords
      (fullFrame (Q := Q) (Y := S.B) S.readout (w.val,i,j)) R) :
    (S.inverseRecords w i j).prescribed p.query = R.prescribed p.query ∧
    (S.inverseRecords w i j).node p.layer.val p.tree.toNat (p.leaf % 4096) =
      R.node p.layer.val p.tree.toNat (p.leaf % 4096) := by
  obtain ⟨v,k,l,eq,rfl⟩ := mem
  have both := S.issued_agreement w i j v k l eq.symm launch hash sk out past cut
  have same : RowAgreement (bank a Q) input (S.inverseAt w i j) (S.inverseAt v k l)
      p.layer.val p.tree.toNat := by
    rcases rowP with ⟨L,T⟩ | ⟨L,T⟩
    · rw [L,T]
      exact both.1
    · rw [L,T]
      exact both.2
  obtain ⟨slots,support,nodes⟩ := same (p.leaf % 4096) p.nonce.val
  refine ⟨?_,nodes⟩
  rw [Records.leaf_prescribed,Records.leaf_prescribed]
  simp only [inverseRecords,← slots]
  cases hit : _root_.Uniform2752.Reader.PaidCylinder.paidLeafFirst (bank a Q) input
      (S.inverseAt w i j) p.layer.val p.tree.toNat (p.leaf % 4096) p.nonce.val with
  | none => rfl
  | some q =>
    obtain ⟨c,rfl,words⟩ := support q hit
    simp only [Option.map_some,extend,dif_pos c.property,words]

#print axioms issued_agreement
#print axioms issued_candidate
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
