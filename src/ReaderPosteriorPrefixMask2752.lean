import ReaderPosteriorInactive2752
import Uniform2752NonceReachedTransfer
import Uniform2752NonceReplayVisits

/-! ReaderPosteriorPrefixMask2752. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.MaskClasses (row2752)
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec focusedEntry_localSeek)
open Alias29.U2754.Images (request untouched)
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros)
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

open Uniform2752.Reader.PaidCylinder (paidBase_covers)
open Uniform2752.Reuse.Mask.LogRows (tau J_HT3)
open ReturnChoice.Source (RingBackground EligiblePaid firstVector lowAway byteAway)

theorem posterior_paid_of_background
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))))
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arr : Arrived x.t x.h w)
    (bg : RingBackground u.raw (u.reference (bank a Q)) x)
    (mem : let f := rowDecisions a Q I u.posteriorOrdinary payload.1
           x.p ∈ keep f.leaf f.branch f.suffix f.top) :
    let y := shift a Q payload.1 u.posteriorOrdinary
    let c := ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p y
    let start := focusedEntry I x.p c
    (∃ z, RingCut x d w z) ∧ (result x .ht0).2.2 = c.val ∧
      LocalSeek x.p (result x .ht0).2.2 start ∧
      Owner.first Owner.zeroExit (focusedOwnerHash x.p y) start := by
  intro y c start
  obtain ⟨clear,one⟩ := (mem_keep_decisions_iff (bank a Q) (paidBase (bank a Q) I) y x.p).mp mem
  obtain ⟨_,coeff,sch,direct⟩ := bg
  have tagged := inputLeaves_eq_shifted_scanInput a Q u payload.1 coeff sch
    (fun i j => undo_trueReplies_endpoint u (bank a Q) _ words 3 0 (by decide) (by decide) i j)
  have agree (j : J_HT3 (domain a Q)) : y j.val = x.h j.val.val :=
    (shift_topCell_eq_reference a Q u payload.1 j).trans (direct _ (topCell_direct j)).symm
  obtain ⟨b,initial,target⟩ := paidBase_covers (bank a Q) (tau (bank a Q) 3 0 y)
    launch tagged (fun j => y j.val) (fun j _ => agree j)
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

#print axioms posterior_paid_of_background

theorem posterior_hasOffer_of_first
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))))
    {trial : Trial Empty}
    {m : Message} {z : Signature size} {digest : BitVec 256} {p : Place}
    (reach : (posteriorSourceWith a Q I u payload owner baseMenu).Reached (domain a Q) trial m z)
    {x : Paid} (first : FirstTrial x trial.sk m trial.h
      (posteriorSourceWith a Q I u payload owner baseMenu).pair digest p)
    (mem : let f := rowDecisions a Q I u.posteriorOrdinary payload.1
           x.p ∈ keep f.leaf f.branch f.suffix f.top) :
    HasOffer x := by
  let src := posteriorSourceWith a Q I u payload owner baseMenu
  have fixed := posteriorSourceWith_fixed a Q I u payload owner baseMenu
  have pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q) :=
    packet_eq_undo_of_trueReplies u (bank a Q) (u.reference (bank a Q)) words
  have bg := reach.firstBackground (bank a Q) fixed pack first
  obtain ⟨d,w,n,c₀,steps,_,_,launch⟩ := Alias29.U2752.LogCap.BootProof.physicalLaunchGoal x first.bank
  obtain ⟨⟨endS,cut⟩,_,start,one⟩ := posterior_paid_of_background a Q I u payload
    words launch (.steps steps (.next rfl)) bg mem
  by_cases active : src.menu.active x.p
  · have elig : EligiblePaid src.raw src.hash x := ⟨⟨d,w,endS,launch,cut⟩,bg⟩
    exact reach.activeFirst (bank a Q) fixed first elig
      (posterior_active_of_eligible a Q I u payload owner baseMenu elig active)
  have fit := reach.fit
  let y := shift a Q payload.1 u.posteriorOrdinary
  let c := ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p y
  let g := focusedOwnerHash x.p y
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  let h := u.reference (bank a Q)
  let Y := SignedRow.PointOwner.offers I {owner with seed := payload.1} u.raw h
  have menuFit : Y.Fits h src.menu := by
    have F := SignedRow.AllRow.fits I (bank a Q) u.raw {owner with seed := payload.1} baseMenu h
    exact ⟨F.fixed,F.visits,F.active,F.record,F.exam⟩
  have record := menuFit.record x.p (by rw [← menuFit.active]; exact active)
  have agree : ∀ q, publicAt x.p q → g q = x.h q := by
    intro q pub
    rw [first.hash,firstHash_off (lowAway q (byteAway pub.1.2.1))]
    exact focused_public_eq_of_fitted a Q u payload.1 src fit (ReaderAgreement.refl _) menuFit.fixed pub
  obtain ⟨_,_,_,_,_,_,_,f,att,_,kept⟩ := fit
  have vec := inactiveVector att kept (bank a Q)
    (show ¬ (f.menu src.menu src.hash).active x.p from active)
    (show RecordsLeaf (f.menu src.menu src.hash) x.p from record)
  have same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (canonical x.p) g := by
    rw [first.key,first.hash,firstVector]
    exact vec.trans (shiftedOwner_vector a Q u payload.1 x.p).symm
  obtain ⟨_,ready,_,_⟩ := cut.facts
  obtain ⟨b,i,j,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,v,_,_,left,_,alt⟩ := front.receipts launch ready rows
  rcases alt with ⟨⟨q,n₁,m,pre,post,_,sel⟩,_⟩ | ⟨k,_,⟨stopAt,eq⟩,_⟩
  · exact ⟨q,t,d,w,endS,b,i,j,launch,cut,front,n₁,m,pre,post,sel⟩
  · subst k
    exact (front.mixedZero (input := I) (g := g) launch rows left.1 stopAt
      start high same agree one).elim

#print axioms posterior_hasOffer_of_first

open ReturnChoice.Source.ReplayVisits (makeShot normalizedShot notBlocked)

theorem posterior_prefixMask
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q)))) :
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    (posteriorSourceWith a Q I u payload owner baseMenu).PrefixMask (domain a Q)
      (fun p => p ∈ keep d.leaf d.branch d.suffix d.top) := by
  intro d
  refine ⟨fun p => posteriorWins_mem_shiftedKeep_of_trueReplies a Q I u payload owner
    baseMenu p words,?_⟩
  rintro p ⟨w,m,z,reach,i,_,_,_,earlier,k,lt,hit⟩ mem
  have blocked := earlier k lt p hit
  have top := reach.fit.2.2.2.1
  unfold Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory.picked at hit
  obtain ⟨x,first⟩ := makeShot top hit m
  have win := posterior_hasOffer_of_first a Q I u payload owner baseMenu words reach first
    (by rw [first.place]; exact mem)
  have success := (normalizedShot first top hit x.r).mp ((_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.shot_iff first.place).mp win)
  exact notBlocked hit success blocked

#print axioms posterior_prefixMask
end
end Uniform2752.Reader.Prep.Measure.Snapshot
