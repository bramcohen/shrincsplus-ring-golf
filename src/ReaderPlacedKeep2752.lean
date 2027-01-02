import ReaderKeptPrefix2752
import Uniform2752NonceMixedReached
import Uniform2752NonceReachedTransfer
import Uniform2752NonceReplayVisits

/-! Placed variant of astra-w23's ReaderPosteriorPrefixMask2752. See ReaderKeptPrefix2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result RingCut)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
  (focusedEntry focusedEntry_spec focusedEntry_localSeek)
open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift rowDecisions Payload)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.PlaceLayers (treesL)
open Uniform2752.Reuse.Mask.LogRows (ownerCarry mem_keep_decisions_iff)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Short2755.Primary.RootGame.Alias29.Census (keep)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (publicAt canonical)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial size)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2900000

open ReturnChoice.Source (RingBackground EligiblePaid firstVector lowAway byteAway)

theorem placed_paid_of_background
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arr : Arrived x.t x.h w)
    (bg : RingBackground u.raw (u.placed (bank a Q)) x)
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
    (fun i j => undo_placed_endpoint u (bank a Q) 3 0 (by decide) (by decide) i j)
  have matched (q : Query) (hq : DirectGate.Direct q) : x.h q = u.reference (bank a Q) q :=
    (direct q hq).trans (placed_eq_reference_of_direct u (bank a Q) hq)
  obtain ⟨b,initial,target⟩ :=
    top_record_of_launch_of_direct a Q I u payload.1 launch matched tagged
  have bound (l : Layer) : treeNumber x.p l < treesL (layerNumber l).val := by
    have := x.p.2.1.isLt
    have := x.p.2.2.1.isLt
    have := x.p.2.2.2.isLt
    cases l <;> simp [treeNumber,treesL,layerNumber] <;> omega
  obtain ⟨_,v,_,cut,carry⟩ := clear_paid_ringCut a Q I u payload.1 launch arr coeff sch matched
    (fun l i j => undo_placed_endpoint u (bank a Q) (layerNumber l).val
      (treeNumber x.p l) ((layerNumber l).isLt.trans (by decide)) (bound l) i j)
    initial target clear
  refine ⟨⟨v,cut⟩,carry.symm,?_,one⟩
  rw [← carry]
  exact focusedEntry_localSeek I x.p c

#print axioms placed_paid_of_background

theorem placed_hasOffer_of_first
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    {trial : Trial Empty}
    {m : Message} {z : Signature size} {digest : BitVec 256} {p : Place}
    (reach : (posteriorPlacedSourceWith a Q I u payload owner baseMenu).Reached (domain a Q) trial m z)
    {x : Paid} (first : FirstTrial x trial.sk m trial.h
      (posteriorPlacedSourceWith a Q I u payload owner baseMenu).pair digest p)
    (mem : let f := rowDecisions a Q I u.posteriorOrdinary payload.1
           x.p ∈ keep f.leaf f.branch f.suffix f.top) :
    HasOffer x := by
  let src := posteriorPlacedSourceWith a Q I u payload owner baseMenu
  have fixed := posteriorPlacedSourceWith_fixed a Q I u payload owner baseMenu
  have pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q) :=
    packet_eq_undo_of_trueReplies u (bank a Q) (u.placed (bank a Q)) (fun _ _ => rfl)
  have bg := reach.firstBackground (bank a Q) fixed pack first
  obtain ⟨d,w,n,c₀,steps,_,_,launch⟩ := Alias29.U2752.LogCap.BootProof.physicalLaunchGoal x first.bank
  obtain ⟨⟨endS,cut⟩,_,start,one⟩ := placed_paid_of_background a Q I u payload
    launch (.steps steps (.next rfl)) bg mem
  by_cases active : src.menu.active x.p
  · have elig : EligiblePaid src.raw src.hash x := ⟨⟨d,w,endS,launch,cut⟩,bg⟩
    exact reach.activeFirst (bank a Q) fixed first elig
      (posteriorPlacedSourceWith_activeObservation a Q I u payload owner baseMenu elig active)
  have fit := reach.fit
  let y := shift a Q payload.1 u.posteriorOrdinary
  let c := ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p y
  let g := focusedOwnerHash x.p y
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  let h := u.placed (bank a Q)
  let Y := SignedRow.PointOwner.offers I {owner with seed := payload.1} u.raw h
  have menuFit : Y.Fits h src.menu := by
    have F := SignedRow.AllRow.fits I (bank a Q) u.raw {owner with seed := payload.1} baseMenu h
    exact ⟨F.fixed,F.visits,F.active,F.record,F.exam⟩
  have record := menuFit.record x.p (by rw [← menuFit.active]; exact active)
  have agree : ∀ q, publicAt x.p q → g q = x.h q := by
    intro q pub
    rw [first.hash,firstHash_off (lowAway q (byteAway pub.1.2.1))]
    exact focused_public_eq_of_fitted_of_direct a Q u payload.1 src fit
      (fun _ hq => placed_eq_reference_of_direct u (bank a Q) hq) menuFit.fixed pub
  obtain ⟨_,_,_,_,_,_,_,f,att,_,kept⟩ := fit
  have vec := inactiveVector att kept (bank a Q)
    (show ¬ (f.menu src.menu src.hash).active x.p from active)
    (show RecordsLeaf (f.menu src.menu src.hash) x.p from record)
  have same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (canonical x.p) g := by
    rw [first.key,first.hash,firstVector]
    exact vec.trans (placed_shiftedOwner_vector a Q u payload.1 x.p)
  obtain ⟨_,ready,_,_⟩ := cut.facts
  obtain ⟨b,i,j,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,v,_,_,left,_,alt⟩ := front.receipts launch ready rows
  rcases alt with ⟨⟨q,n₁,m,pre,post,_,sel⟩,_⟩ | ⟨k,_,⟨stopAt,eq⟩,_⟩
  · exact ⟨q,t,d,w,endS,b,i,j,launch,cut,front,n₁,m,pre,post,sel⟩
  · subst k
    exact (front.mixedZero (input := I) (g := g) launch rows left.1 stopAt
      start high same agree one).elim

#print axioms placed_hasOffer_of_first

open ReturnChoice.Source.ReplayVisits (makeShot normalizedShot notBlocked)

theorem placed_keep_prefixMask
    (a : Adversary signSub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    let d := rowDecisions a Q I u.posteriorOrdinary payload.1
    (posteriorPlacedSourceWith a Q I u payload owner baseMenu).PrefixMask (domain a Q)
      (fun p => p ∈ keep d.leaf d.branch d.suffix d.top) := by
  intro d
  refine ⟨fun p => posteriorPlacedWins_mem_shiftedKeep a Q I u payload owner
    baseMenu p,?_⟩
  rintro p ⟨w,m,z,reach,i,_,_,_,earlier,k,lt,hit⟩ mem
  have blocked := earlier k lt p hit
  have top := reach.fit.2.2.2.1
  unfold Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory.picked at hit
  obtain ⟨x,first⟩ := makeShot top hit m
  have win := placed_hasOffer_of_first a Q I u payload owner baseMenu reach first
    (by rw [first.place]; exact mem)
  have success := (normalizedShot first top hit x.r).mp ((_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.shot_iff first.place).mp win)
  exact notBlocked hit success blocked

open OracleComp
open _root_.Alias29.U2752.Signer.TopTokens renaming mark → tokenMark
open Alias29.Digest (Answer)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior
  (observedWords frameLive frameDecoder)

theorem placed_keep_readback (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign) {coin : Draw} (u : Snapshot (domain a Q) coin)
    (x : Payload) (owner : SignedRow.PointOwner) (menu : Menu Supplier.Var)
    (game : Game Answer) (shell : Panel signSub.sizes Empty)
    (tree : Raw signSub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule)
    (live : frameLive a Q I u.posteriorOrdinary x.1 = true) :
    let src := posteriorPlacedSourceWith a Q I u x owner menu
    let old := posteriorSourceWith a Q I u x owner menu
    let r := posteriorPlacedRowWith a Q I u x owner menu game shell tree rule
    let f := rowDecisions a Q I u.posteriorOrdinary x.1
    let A := fun p => p ∈ FrameDigest.keep f
    let service : Signing := { r.signing with accepted := A }
    tokenMark src.pair = tokenMark old.pair →
    src.PrefixMask (domain a Q) A ∧
      ∀ k : Salt × Message, service.digest r.menu (u.placed (bank a Q)) k =
        frameDecoder a Q I u.raw u.posteriorOrdinary x.1
          (observedWords a Q u.posteriorOrdinary k) := by
  intro src old r f A service marks
  refine ⟨placed_keep_prefixMask a Q I u x owner menu,?_⟩
  intro k
  exact (placed_mask_digest_iff_at_pick a Q I u x owner menu game shell tree rule
    A k live marks).mpr (fun _ _ => Iff.rfl)

#print axioms placed_keep_readback
#print axioms placed_keep_prefixMask
end
end Uniform2752.Reader.Prep.Measure.Snapshot
