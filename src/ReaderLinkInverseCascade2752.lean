import ReaderLinkInverseSearch2752
import ReaderLinkInverseStore2752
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

theorem issued_cascade {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u z : MachineState} {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (cut : RingCut x d u z) :
    let y := S.inverseAt w i j
    let C := paidBase (bank a Q) input
    let s := x.p.2.2
    let t₂ := tau (bank a Q) 2 s.2.val y
    let t₁ := tau (bank a Q) 1 (s.1.val + 512*s.2.val) y
    ∃ (c₂ : Fin (newCT 3)) (r₂ : PaidCell (domain a Q) (0,0,0,s.2) .ht2 → Option Ans)
      (b₂ : Opp 2) (c₁ : Fin (newCT 2)) (r₁ : PaidCell (domain a Q) (0,0,s) .ht1 → Option Ans)
      (b₁ : Opp 1),
      (top (bank a Q) C).tag (bank a Q) s.2 y = some (s.2,t₂,c₂) ∧
      paidHit (0,0,0,s.2) .ht2 t₂ c₂ r₂ b₂ ∧ S.coveredRecord w i j r₂ ∧
      (suffix (bank a Q) C).tag (bank a Q) s y = some (s,t₁,c₁) ∧
      paidHit (0,0,s) .ht1 t₁ c₁ r₁ b₁ ∧ S.coveredRecord w i j r₁ := by
  intro y C s t₂ t₁
  obtain ⟨b₃,initial,first⟩ := S.inverse_target w i j launch hash sk
  let c₂ := outCarry 3 (by decide) b₃ s.2
  obtain ⟨_,caller₂,_,chain₂,search₂,one₂⟩ := ring_chain_search cut .ht2
  have target₂ : readTarget caller₂ = c₂.val :=
    (congrArg readTarget (show caller₂ = u from search₂.entry.prior)).trans first
  obtain ⟨r₂,b₂,record₂,covered₂,output₂⟩ := S.inverse_search w i j launch hash sk out past
    chain₂ search₂ one₂ (0,0,0,s.2) rfl c₂ target₂
  have tag₂ : (top (bank a Q) C).tag (bank a Q) s.2 y = some (s.2,t₂,c₂) := by
    change (rec3 (bank a Q) C y).map _ = _
    change rec3 (bank a Q) C y = some b₃ at initial
    rw [initial] <;> rfl
  have prev := S.suffix_prev w i j s tag₂ record₂
    (S.covered_match w i j w i j rfl record₂ covered₂)
  let c₁ := outCarry 2 (by decide) b₂ s.1
  obtain ⟨_,caller₁,_,chain₁,search₁,one₁⟩ := ring_chain_search cut .ht1
  have target₁ : readTarget caller₁ = c₁.val := by
    rcases search₁.entry.target with ⟨bad,_⟩ | carry
    · cases bad
    · exact carry.trans (output₂ s.1 rfl)
  obtain ⟨r₁,b₁,record₁,covered₁,_⟩ := S.inverse_search w i j launch hash sk out past
    chain₁ search₁ one₁ (0,0,s) rfl c₁ target₁
  have tag₁ : (suffix (bank a Q) C).tag (bank a Q) s y = some (s,t₁,c₁) := by
    change (suffix (bank a Q) C).prev s y = some b₂ at prev
    unfold Step.tag
    rw [prev] <;> rfl
  exact ⟨c₂,r₂,b₂,c₁,r₁,b₁,tag₂,record₂,covered₂,tag₁,record₁,covered₁⟩

#print axioms issued_cascade
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
