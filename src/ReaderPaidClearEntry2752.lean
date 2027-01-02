import ReaderPaidChain2752
import ReaderPaidReceiptCascade2752

/-! See ReaderPaidClearEntry2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.SignerLog.Scan.TargetStages (readTarget)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut result)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Uniform2752.Reader.PaidCylinder (paidBase paidBase_covers)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift)
open Uniform2752.Reuse.Mask.LogRows
  (Cylinders rec3 rec0 clear_ownerCarry_of_rec0 outCarry ownerCarry top suffix branch Step tau leaves Opp q_end)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (PaidStep ringCut_of_paidSteps)
open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Alias29.U2752.Signer.Scan.Attached.Route (row)
open Alias29.U2754.Images (RawTable)
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reader.PaidCylinder (paidCylinders)

open Alias29.U2752.MaskClasses (row2752 kindRow offerAddr2752 htOfKind placeOf)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2752.OfferClass (offerOf)
open Alias29.U2752.LogHeap.Logical.Traverse (PaidRow)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
  (Chain HandedAt search input)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Entry)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open Alias29.U2752.SignerLog.Scan.TargetStages (successPC)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.PaidCylinder (PaidCell paid_record_with_rows matches_seenMap)
open Uniform2752.Reuse.Mask.LogRows (paidVisit fullBlock)

theorem paidCell_direct {D : Finset Query} {p : Place} {l : Layer} (j : PaidCell D p l) :
    DirectGate.Direct j.val.val := by
  have first : j.val.val.1 = 0 := by
    by_contra ne
    have rowEq := j.property
    change row2752 j.val.val = some _ at rowEq
    simp only [row2752,kindRow,offerAddr2752,offerOf,classifyQuery,if_pos ne] at rowEq
    split_ifs at rowEq <;> simp [htOfKind,placeOf] at rowEq
  apply paidRow_direct (p := p) (l := l)
  refine ⟨first,?_⟩
  cases l <;> exact j.property

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {x : Paid} {d w : MachineState}
    (launch : Launch x d w)
    {raw : RawTable} {H : Hash} (coeff : CoeffAt x.sk raw x.h) (sch : Scheduled raw H x.h)
    (direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q)
    (endpoints : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q)

include launch coeff sch direct endpoints


theorem handoff_of_clear_entry {l : Layer} {before : MachineState}
    (chainAt : Chain x d w l before) (c : Fin (newCT (layerNumber l).succ.val))
    (target : ∀ {caller}, Entry x d w l (input x l) before caller → readTarget caller = c.val)
    (clear :
      let y := shift a Q seed u.posteriorOrdinary
      ¬ paidVisit (D := domain a Q) x.p l
        (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) y) c (fun j => y j.val)) :
    let y := shift a Q seed u.posteriorOrdinary
    ∃ s t z b, HandedAt x d w l (input x l) before s t (result x l).2.2
      (treeRun x.h before l).1 z ∧
      (paidCylinders (D := domain a Q) x.p l
        (tau (bank a Q) (layerNumber l).val (treeNumber x.p l) y) c).select
          (fun j => y j.val) = some b ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        (result x l).2.2 = (b i).val % newCT (layerNumber l).val := by
  intro y
  obtain ⟨s,t,r⟩ := search launch chainAt.facts.2.1
  have entry := r.entry
  have block : fullBlock (D := domain a Q) (fun j : PaidCell (domain a Q) x.p l => y j.val) x.h :=
    fun j => (shift_paidCell_eq_reference a Q u seed j).trans (direct _ (paidCell_direct j)).symm
  obtain ⟨skEq,treeEq,treeBound⟩ := entry.builderInputs
  obtain ⟨v,qs,_,build,_⟩ := entry.commonBuild launch x.h
  have tagged := PhysicalTerminal.taggedLeaf_of_builder a Q u seed build skEq coeff sch
    (by rw [treeEq]; exact treeBound)
    (fun i j => by simpa only [treeEq] using endpoints l i j)
  rw [treeEq] at tagged
  have hit : (treeRun x.h before l).1.pc = successPC l := by
    by_contra miss
    exact clear ⟨x,d,w,before,s,_,launch,entry,block,rfl,target entry,tagged,miss⟩
  obtain ⟨z,hand⟩ := r.handoff_of_tree hit
  obtain ⟨trace,b,_,record,out⟩ := paid_record_with_rows (bank a Q) x.p l _
    c launch entry rfl (target entry) tagged hit
  refine ⟨s,t,z,b,hand,?_,fun i hi => hand.step.1.symm.trans (out i hi)⟩
  exact Cylinders.select_of_success _ record
    ((matches_seenMap x.h trace _).mpr (fun j _ => block j))

#print axioms paidCell_direct
#print axioms handoff_of_clear_entry
end
end Uniform2752.Reader.Prep.Measure.Snapshot
