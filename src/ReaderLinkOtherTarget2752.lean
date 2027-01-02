import ReaderLinkSlotAgreement2752
import ReaderLinkCallerSupport2752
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

def topCover (f : Fin 412) :=
  let y := S.inverseAt w i j
  let t := tau (bank a Q) 2 f.val y
  ∃ (c : Fin (newCT 3)) (r : PaidCell (domain a Q) (0,0,0,f) .ht2 → Option Ans) (b : Opp 2),
    (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) f y = some (f,t,c) ∧
    paidHit (0,0,0,f) .ht2 t c r b ∧ S.coveredRecord w i j r

def suffixCover (s : Tail) :=
  let y := S.inverseAt w i j
  let t := tau (bank a Q) 1 (s.1.val + 512*s.2.val) y
  ∃ (c : Fin (newCT 2)) (r : PaidCell (domain a Q) (0,0,s) .ht1 → Option Ans) (b : Opp 1),
    (suffix (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) s y = some (s,t,c) ∧
    paidHit (0,0,s) .ht1 t c r b ∧ S.coveredRecord w i j r

theorem issued_covers {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u z : MachineState} {sig : Signature _root_.Alias29.U2752.SignerLog.sub.sizes}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)
    (out : evalWithAnswerFn x.h (machinePrograms _root_.Alias29.U2752.SignerLog.sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (cut : RingCut x d u z) :
    S.topCover w i j x.p.2.2.2 ∧ S.suffixCover w i j x.p.2.2 := by
  obtain ⟨c,r,b,e,m,o,ht,hr,hc,ht',hr',hc'⟩ := S.issued_cascade w i j launch hash sk out past cut
  exact ⟨⟨c,r,b,ht,hr,hc⟩,⟨e,m,o,ht',hr',hc'⟩⟩

variable {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d u before caller : MachineState}
    (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d u) (hash : x.h = S.finalHash w i j) (sk : x.sk = key i j)

include hash in
theorem other_match {p : Place} {L : Layer} {r : PaidCell (domain a Q) p L → Option Ans}
    (cov : S.coveredRecord w i j r) : Cylinders.matchesBlock r (fun j => x.h j.val.val) := by
  intro q ans hit
  exact (congrFun hash q.val.val).trans (cov q ans hit).1

include launch hash sk in
theorem other_top_target {n : ℕ} (entry : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d u .ht2 n before caller)
    {t : Tri 2} {c : Fin (newCT 3)}
    (tag : (top (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) x.p.2.2.2
      (S.inverseAt w i j) = some (x.p.2.2.2,t,c)) :
    readTarget caller = c.val := by
  obtain ⟨b,sel,carry⟩ := S.inverse_target w i j launch hash sk
  change (rec3 (bank a Q) (paidBase (bank a Q) input) (S.inverseAt w i j)).map _ = _ at tag
  rw [sel,Option.map_some] at tag
  have e : outCarry 3 (by decide) b x.p.2.2.2 = c :=
    congrArg (fun a => a.2.2) (Option.some.inj tag)
  exact (congrArg readTarget (show caller = u from entry.prior)).trans
    (carry.trans (congrArg Fin.val e))

include launch hash sk in
theorem other_suffix_target (cover : S.topCover w i j x.p.2.2.2)
    (chain : Chain x d u .ht1 before)
    (entry : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Entry x d u .ht1 (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.input x .ht1) before caller)
    {t : Tri 1} {c : Fin (newCT 2)}
    (tag : (suffix (bank a Q) (paidBase (bank a Q) input)).tag (bank a Q) x.p.2.2
      (S.inverseAt w i j) = some (x.p.2.2,t,c)) :
    readTarget caller = c.val := by
  obtain ⟨c₂,r,b,tag₂,ok,cov⟩ := cover
  have sel := S.suffix_prev w i j x.p.2.2 tag₂ ok (S.covered_match w i j w i j rfl ok cov)
  unfold Step.tag at tag
  rw [sel,Option.map_some] at tag
  have e : outCarry 2 (by decide) b x.p.2.2.1 = c :=
    congrArg (fun a => a.2.2) (Option.some.inj tag)
  rcases entry.target with ⟨bad,_⟩ | target
  · cases bad
  cases chain with
  | mid _ h =>
    have ct := S.other_top_target w i j launch hash sk h.search.entry tag₂
    have physical := S.inverse_builder w i j launch hash sk h.search.entry
    have back := ok.entry_success_of_match (bank a Q) launch h.search.entry rfl ct physical
      (S.other_match w i j hash cov)
    obtain ⟨_,step⟩ := h.search.carry (h.search.tag.mpr h.one)
    exact target.trans (step.step.1.symm.trans
      ((back.2 x.p.2.2.1 rfl).trans (congrArg Fin.val e)))

#print axioms issued_covers
#print axioms other_match
#print axioms other_top_target
#print axioms other_suffix_target
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
