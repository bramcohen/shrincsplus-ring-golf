import ReaderPaidClearChain2752
import ReaderFocusedOwnerPublic2752

/-! See ReaderPosteriorPaidLaunch2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.MaskClasses (row2752)
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec focusedEntry_localSeek)
open Alias29.U2754.Images (Bank request untouched)
open Alias29.Images.Tree (seed128)
open Alias29.Contest (extend)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift rowDecisions Payload)
open Uniform2752.Reader.FocusedOwner (E focus)
open Uniform2752.Reader.PM (quarter_book mask Nonces packets tupleCells packetRow)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.PlaceLayers (allSched total treesL)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_off_quarter phiShift_at_zero deepZeros)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows (ownerCarry clearAt mem_keep_decisions_iff leaves q_end)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Short2755.Primary.RootGame.Alias29.Census (keep)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low DCell deepQuery deep_low cellVal)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter packed ring_inj)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (Count)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (Ordered vectorAt physicalZeros)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (publicAt canonical atOne)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (request_low)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2900000


open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut)

theorem posterior_paid_of_keep
    (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))))
    {trial : Trial Empty}
    (fit : (posteriorSourceWith a Q I u payload owner baseMenu).Fits (domain a Q) trial)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arr : Arrived x.t x.h w)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (mem : let f := rowDecisions a Q I u.posteriorOrdinary payload.1
           x.p ∈ keep f.leaf f.branch f.suffix f.top) :
    let y := shift a Q payload.1 u.posteriorOrdinary
    let c := ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p y
    let start := focusedEntry I x.p c
    (∃ z, RingCut x d w z) ∧ (result x .ht0).2.2 = c.val ∧
      LocalSeek x.p (result x .ht0).2.2 start ∧
      Owner.first Owner.zeroExit (focusedOwnerHash x.p y) start := by
  intro y c start
  let src := posteriorSourceWith a Q I u payload owner baseMenu
  have fixed := posteriorSourceWith_fixed a Q I u payload owner baseMenu
  obtain ⟨clear,one⟩ := (mem_keep_decisions_iff (bank a Q) (paidBase (bank a Q) I) y x.p).mp mem
  have pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q) :=
    packet_eq_undo_of_trueReplies u (bank a Q) (u.reference (bank a Q)) words
  have aux := fit
  obtain ⟨_,_,co,_,_,_,_,r,att,_,kept⟩ := aux
  have coeff : TopReplay.CoeffAt x.sk src.raw x.h := by rw [sameKey,sameHash]; exact co
  have sch : TopReplay.Scheduled src.raw src.hash x.h := by
    rw [sameHash]
    exact TopReplay.scheduled att kept (bank a Q) pack
  have direct : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q := by
    intro q hq
    rw [sameHash]
    exact DirectGate.read att kept (bank a Q)
      (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) hq
  have tagged := inputLeaves_eq_shifted_scanInput a Q u payload.1 coeff sch
    (fun i j => undo_trueReplies_endpoint u (bank a Q) _ words 3 0 (by decide) (by decide) i j)
  obtain ⟨b,initial,target⟩ :=
    top_record_of_fitted_launch a Q I u payload.1 src fit (ReaderAgreement.refl _) fixed launch sameHash tagged
  have bound (l : Layer) : treeNumber x.p l < treesL (layerNumber l).val := by
    have := x.p.2.1.isLt
    have := x.p.2.2.1.isLt
    have := x.p.2.2.2.isLt
    cases l <;> simp [treeNumber,treesL,layerNumber] <;> omega
  obtain ⟨cut,carry⟩ := ringCut_of_clearAt a Q u payload.1 launch coeff sch direct
    (fun l i j => undo_trueReplies_endpoint u (bank a Q) _ words (layerNumber l).val
      (treeNumber x.p l) ((layerNumber l).isLt.trans (by decide)) (bound l) i j)
    I arr b initial target clear
  refine ⟨cut,carry,?_,one⟩
  rw [carry]
  exact focusedEntry_localSeek I x.p c

#print axioms posterior_paid_of_keep
end
end Uniform2752.Reader.Prep.Measure.Snapshot
