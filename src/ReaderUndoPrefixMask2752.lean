import ReaderPosteriorPrefixMask2752

/-! ReaderIssuedUndoMask2752. -/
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

open Uniform2752.Reader.PaidCylinder (paidBase_covers)
open Uniform2752.Reuse.Mask.LogRows (tau J_HT3)
open ReturnChoice.Source (RingBackground EligiblePaid firstVector lowAway byteAway)

open Uniform2752.Reader.PM.UpperWalk (undo)
variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {V : Type} (src : ReturnChoice.Source V)

def undoKeep (p : Place) : Prop :=
  let u := undo src.raw src.hash (domain a Q)
  let f := rowDecisions a Q I u.posteriorOrdinary src.seed
  p ∈ keep f.leaf f.branch f.suffix f.top

theorem undo_paid_of_background
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arr : Arrived x.t x.h w)
    (bg : RingBackground src.raw src.hash x) (mem : undoKeep a Q I src x.p) :
    let u := undo src.raw src.hash (domain a Q)
    let y := shift a Q src.seed u.posteriorOrdinary
    let c := ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p y
    let start := focusedEntry I x.p c
    (∃ z, RingCut x d w z) ∧ (result x .ht0).2.2 = c.val ∧
      LocalSeek x.p (result x .ht0).2.2 start ∧
      Owner.first Owner.zeroExit (focusedOwnerHash x.p y) start := by
  intro u y c start
  obtain ⟨clear,one⟩ := (mem_keep_decisions_iff (bank a Q) (paidBase (bank a Q) I) y x.p).mp mem
  obtain ⟨_,coeff,sch,direct⟩ := bg
  have ref := undo_agreement (bank a Q) src.raw src.hash
  have reads : ∀ q, DirectGate.Direct q → x.h q = u.reference (bank a Q) q :=
    fun q hq => (direct q hq).trans (ref.direct q hq)
  have tagged := inputLeaves_eq_shifted_scanInput a Q u src.seed coeff sch (fun _ _ => rfl)
  have agree (j : J_HT3 (domain a Q)) : y j.val = x.h j.val.val :=
    (shift_topCell_eq_reference a Q u src.seed j).trans (reads _ (topCell_direct j)).symm
  obtain ⟨b,initial,target⟩ := paidBase_covers (bank a Q) (tau (bank a Q) 3 0 y)
    launch tagged (fun j => y j.val) (fun j _ => agree j)
  obtain ⟨cut,carry⟩ := ringCut_of_clearAt a Q u src.seed launch coeff sch reads
    (fun _ _ _ => rfl) I arr b initial target clear
  refine ⟨cut,carry,?_,one⟩
  rw [carry]
  exact focusedEntry_localSeek I x.p c

#print axioms undo_paid_of_background

variable (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket = (undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (recorded : ∀ p, ¬ src.menu.active p → RecordsLeaf src.menu p)
    (observe : ∀ x : Paid, EligiblePaid src.raw src.hash x → src.menu.active x.p →
      src.ActiveObservation x.p (result x .ht0).2.2)

include fixed pack recorded observe

theorem undo_hasOffer_of_first
    {trial : Trial Empty} {m : Message} {z : Signature size} {digest : BitVec 256} {p : Place}
    (reach : src.Reached (domain a Q) trial m z)
    {x : Paid} (first : FirstTrial x trial.sk m trial.h src.pair digest p)
    (mem : undoKeep a Q I src x.p) : HasOffer x := by
  let u := undo src.raw src.hash (domain a Q)
  have ref := undo_agreement (bank a Q) src.raw src.hash
  have bg := reach.firstBackground (bank a Q) fixed pack first
  obtain ⟨d,w,n,c₀,steps,_,_,launch⟩ := Alias29.U2752.LogCap.BootProof.physicalLaunchGoal x first.bank
  obtain ⟨⟨endS,cut⟩,_,start,one⟩ := undo_paid_of_background a Q I src
    launch (.steps steps (.next rfl)) bg mem
  by_cases active : src.menu.active x.p
  · have elig : EligiblePaid src.raw src.hash x := ⟨⟨d,w,endS,launch,cut⟩,bg⟩
    exact reach.activeFirst (bank a Q) fixed first elig
      (observe x elig active)
  have fit := reach.fit
  let y := shift a Q src.seed u.posteriorOrdinary
  let c := ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p y
  let g := focusedOwnerHash x.p y
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  have record := recorded x.p active
  have agree : ∀ q, publicAt x.p q → g q = x.h q := by
    intro q pub
    rw [first.hash,firstHash_off (lowAway q (byteAway pub.1.2.1))]
    exact focused_public_eq_of_fitted a Q u src.seed src fit ref fixed pub
  obtain ⟨_,_,_,_,_,_,_,f,att,_,kept⟩ := fit
  have vec := inactiveVector att kept (bank a Q)
    (show ¬ (f.menu src.menu src.hash).active x.p from active)
    (show RecordsLeaf (f.menu src.menu src.hash) x.p from record)
  have same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (canonical x.p) g := by
    rw [first.key,first.hash,firstVector]
    exact (vec.trans (ref.vector src.seed x.p)).trans (shiftedOwner_vector a Q u src.seed x.p).symm
  obtain ⟨_,ready,_,_⟩ := cut.facts
  obtain ⟨b,i,j,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,v,_,_,left,_,alt⟩ := front.receipts launch ready rows
  rcases alt with ⟨⟨q,n₁,m,pre,post,_,sel⟩,_⟩ | ⟨k,_,⟨stopAt,eq⟩,_⟩
  · exact ⟨q,t,d,w,endS,b,i,j,launch,cut,front,n₁,m,pre,post,sel⟩
  · subst k
    exact (front.mixedZero (input := I) (g := g) launch rows left.1 stopAt
      start high same agree one).elim

#print axioms undo_hasOffer_of_first

open ReturnChoice.Source.ReplayVisits (makeShot normalizedShot notBlocked)

theorem undo_prefixMask : src.PrefixMask (domain a Q) (undoKeep a Q I src) := by
  have obs : src.ReachedObservation (domain a Q) := by
    intro w m z reach q key l al calls paid active
    exact observe l.x (al.eligiblePaid reach (bank a Q) fixed pack) active
  refine ⟨fun p => wins_mem_undoKeep a Q I src fixed pack obs p,?_⟩
  rintro p ⟨w,m,z,reach,i,_,_,_,earlier,k,lt,hit⟩ mem
  have blocked := earlier k lt p hit
  have top := reach.fit.2.2.2.1
  unfold Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory.picked at hit
  obtain ⟨x,first⟩ := makeShot top hit m
  have win := undo_hasOffer_of_first a Q I src fixed pack recorded observe reach first
    (by rw [first.place]; exact mem)
  have success := (normalizedShot first top hit x.r).mp ((Count.shot_iff first.place).mp win)
  exact notBlocked hit success blocked

#print axioms undo_prefixMask
end
end Uniform2752.Reader.Prep.Measure.Snapshot
