import ReaderLinkOtherCaller2752
import ReaderLinkLeafStage2752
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

theorem issued_order {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u z : MachineState} {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (cut : RingCut x d u z)
    (ag : S.linkReplay w i j) (off : ¬ S.inverseL w.val i j)
    (p : Packet) (a₀ b₀ : Ans)
    (rowP : (p.layer.val = 2 ∧ p.tree.toNat = x.p.2.2.2.val) ∨
      (p.layer.val = 1 ∧ p.tree.toNat = x.p.2.2.1.val + 512*x.p.2.2.2.val))
    (seen₁ : S.linkSeen w i j p.query) (ans₁ : S.linkHash w i j p.query = a₀)
    (seen₂ : S.linkSeen w i j (p.repeatQuery a₀)) (ans₂ : S.linkHash w i j (p.repeatQuery a₀) = b₀)
    (node : (S.inverseRecords w i j).node p.layer.val p.tree.toNat (p.leaf % 4096) =
      some (_root_.Alias29.U2752.LeafAnswer.node p.layer b₀))
    (first : S.signerAt w i j p.query → S.calledOn w i j x.p.2.2 p.query)
    (second : S.signerAt w i j (p.repeatQuery a₀) → S.calledOn w i j x.p.2.2 (p.repeatQuery a₀)) :
    ((S.inverseRecords w i j).slot p = some p.query ∧ a₀ = (S.inverseRecords w i j).W p.query) ∨
      ∃ k m, k < m ∧ S.exteriorRead w.val i j k p.query a₀ ∧
        S.exteriorRead w.val i j m (p.repeatQuery a₀) b₀ := by
  letI := S.memberTab
  have small : p.layer.val < 3 := by omega
  have width : _root_.Alias29.U2752.LeafAnswer.width p.layer = 119 := by
    rcases rowP with ⟨l,_⟩ | ⟨l,_⟩
    · rw [show p.layer = 2 from Fin.ext l]
      decide +kernel
    · rw [show p.layer = 1 from Fin.ext l]
      decide +kernel
  have valid : treeAddr p.layer.val p.tree.toNat ≠ none := by
    rcases rowP with ⟨l,t⟩ | ⟨l,t⟩
    · simp [treeAddr,l,t,x.p.2.2.2.isLt]
    · have bound : x.p.2.2.1.val + 512*x.p.2.2.2.val < 512*412 := by omega
      simp [treeAddr,l,t,bound]
  obtain ⟨hi,lo⟩ := S.issued_covers w i j launch hash sk out past cut
  obtain ⟨R,mem,clear⟩ := clear_candidate (Q := Q) (Y := S.B) S.readout S.exteriorService
    S.inverseRecords w i j off
  obtain ⟨words,nodes⟩ := S.issued_candidate w i j launch hash sk out past cut p rowP R mem
  refine leaf_transfer (S.inverseRecords w i j) R clear p a₀ b₀ width node ?_ ?_
    (fun _ _ h => words.symm.trans h) (fun _ _ _ _ _ _ h => nodes.symm.trans h)
  · refine (S.lower_stage w i j ag seen₁ ans₁ small (.inl (leaf_input p).1)).imp_left ?_
    intro sign
    obtain ⟨slot,word⟩ := (S.other_caller w i j hi lo p a₀ valid (first sign)).1 rfl
    have memQ := S.seen_in_domain w i j ag seen₁
    exact ⟨slot,ans₁.symm.trans ((S.final_cell w i j ⟨p.query,memQ⟩).symm.trans word)⟩
  · refine (S.lower_stage w i j ag seen₂ ans₂ small (.inr (leaf_repeat p a₀).1)).imp_left ?_
    exact fun sign => (S.other_caller w i j hi lo p a₀ valid (second sign)).2 rfl

#print axioms issued_order
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
