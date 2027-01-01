import Uniform2752NonceRelatedUpper

/-! NonceOverlayCarry2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book


namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Alias29.U2752.Signer.Scan.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (request_low)
open Short2755.Primary.RootGame.FitsCert (P)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Reader.PlaceLayers (cls)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FirstTrial firstHash_off firstHash)

open Uniform2752.Reader.PlaceLayers (allTrees)
open Uniform2752.Reader.Program (queryList)
open TopReplay (mixed Scheduled)
attribute [local irreducible] allTrees

variable {raw : RawTable} {p : P} {h g H G : Hash}


theorem eligiblePaid_iff_of_schedule (sch : Scheduled raw h g)
    (dir : ∀ q, DirectGate.Direct q → g q = h q) (x : Paid) :
    EligiblePaid raw h x ↔ EligiblePaid raw g x := by
  have rel : RelatedUpper raw x.p h g :=
    ⟨mixedOnList sch,fun q d _ => (dir q d).symm⟩
  have rev : RelatedUpper raw x.p g h := by
    refine ⟨?_,fun q d _ => dir q d⟩
    intro q mem
    rw [← UpperWalk.onList _ _ (allTrees 0) rel.1] at mem
    exact (rel.1 q mem).symm
  constructor
  · rintro ⟨ring,leaves,coeff,old,hit⟩
    exact ⟨ring,leaves.trans rel.leaves,coeff,rel.scheduled old,
      fun q d => (hit q d).trans (dir q d).symm⟩
  · rintro ⟨ring,leaves,coeff,old,hit⟩
    exact ⟨ring,leaves.trans rev.leaves,coeff,rev.scheduled old,
      fun q d => (hit q d).trans (dir q d)⟩

def offerCarryOf (raw : RawTable) (h : Hash) (p : P) : Fin (2^64) :=
  if e : ∃ x : Paid, x.p = p ∧ EligiblePaid raw h x then
    ⟨(result e.choose .ht0).2.2,e.choose_spec.2.carry_lt⟩
  else 0

theorem offerCarryOf_congr (sch : Scheduled raw h g)
    (dir : ∀ q, DirectGate.Direct q → g q = h q) (p : P) :
    offerCarryOf raw h p = offerCarryOf raw g p := by
  have test : (∃ x : Paid, x.p = p ∧ EligiblePaid raw h x) ↔
      (∃ x : Paid, x.p = p ∧ EligiblePaid raw g x) :=
    exists_congr fun x => and_congr_right fun _ => eligiblePaid_iff_of_schedule sch dir x
  unfold offerCarryOf
  by_cases l : ∃ x : Paid, x.p = p ∧ EligiblePaid raw h x
  · have r := test.mp l
    rw [dif_pos l,dif_pos r]
    apply Fin.ext
    exact ((eligiblePaid_iff_of_schedule sch dir _).mp l.choose_spec.2).carry
      r.choose_spec.2 (l.choose_spec.1.trans r.choose_spec.1.symm)
  · rw [dif_neg l,dif_neg (mt test.mpr l)]

#print axioms eligiblePaid_iff_of_schedule
#print axioms offerCarryOf_congr
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
