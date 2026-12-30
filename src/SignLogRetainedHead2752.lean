import SignLogRetainedTop2752
import SignHeadTargets
import SignHeadReveals
import SignLogLinkedColumns2752

/-! See SignLogRetainedHead2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Issue (Prefix ownerStop)
open Attached.Route.HeadTrail (labels nonces divisor)
open Uniform2752.CountScreen (newCT)

structure UpperStages (x : Paid) {d endState : MachineState}
    (pr : PathWire.Prior x.p d endState) : Prop where
  two : StageReturn x d .ht2 pr.call2 pr.two.first
  one : StageReturn x d .ht1 pr.call1 pr.one.first
  zero : StageReturn x d .ht0 pr.call0 pr.zero.first
  pickTwo : Attached.Route.Picked x.p .ht2 pr.two.pairs pr.two.first
  pickOne : Attached.Route.Picked x.p .ht1 pr.one.pairs pr.one.first
  pickZero : Attached.Route.Picked x.p .ht0 pr.zero.pairs pr.zero.first

theorem Front.headPrior (f : Front x d w y u z a b)
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ pr : PathWire.Prior x.p d z,
      pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧ HeadTrail.Inputs pr ∧ UpperStages x pr ∧
      ∀ l, PathWire.LowerSiblings x.p l (pr.pairs l) (pr.first l) := by
  obtain ⟨s0,z',prev,finalStep⟩ := ready
  obtain ⟨_,_,s1,_,_,two,one⟩ := prev
  obtain ⟨_,_,_,_,_,_,_,a2,ret2,h2,b2,slots2,_,_⟩ := two
  obtain ⟨_,_,_,_,_,_,_,a1,ret1,h1,b1,slots1,_,_⟩ := one
  obtain ⟨_,_,pre,_,_,_,_,a0,ret0,h0,b0,slots0,_,_⟩ := finalStep
  have same : z' = z := by
    have p : Prefix image x.h ownerStop u z' 359 := pre
    exact congrArg Prod.fst ((p 0).symm.trans (f.pre 0))
  subst z'
  let pr : PathWire.Prior x.p d z :=
    ⟨w,s1,s0,z,launch.table,launch.top,launch.frame,a2,a1,a0,fun _ _ _ => rfl⟩
  refine ⟨pr,rfl,rfl,⟨h2,h1,h0,fun _ _ => rfl⟩,⟨launch.blank,launch.other,?_,?_⟩,⟨ret2.2.1,ret1.2.1,ret0.2.1,ret2.2.2,ret1.2.2,ret0.2.2⟩,?_⟩
  · apply HeadTrail.four
    · exact b0.1
    · exact b1.1
    · exact b2.1
    · exact launch.nonce
  · apply HeadTrail.four
    · exact b0.2.1
    · exact b1.2.1
    · exact b2.2.1
    · exact launch.label
  · intro l
    cases l with
    | ht2 => exact slots2
    | ht1 => exact slots1
    | ht0 => exact slots0

theorem handBuffer {p : Uniform2752.Digest.Place} {l : Attached.Layer}
    {stage : PathWire.Stage p (Attached.lower l) s t}
    (hand : Attached.Route.Handed l stage) : highFrame stage.first t := by
  have limit : ∀ k : Fin 4, ∀ m : Lower.Layer, PathWire.start k m ≤ 32 := by
    intro k m
    cases m <;> revert k <;> decide +kernel
  have room : Attached.Route.cursor p l ≤ 32 := by
    rw [Attached.Route.cursor_eq]
    exact limit _ _
  intro q hq
  have addr := Lower.dst_nat room
  have marks := Attached.mark_bounds l
  apply hand.after.frame
  refine ⟨⟨.inr (by omega),?_⟩,by rintro rfl; exact absurd hq (by decide),.inr (by omega)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (e|e|e|e|e) <;> rw [e] at hq <;> cases l <;> exact absurd hq (by decide)

structure KeptHead (r : Retained x d w z s i) : Prop where
  stages : UpperStages x r.pr
  zeroHigh : highFrame r.pr.zero.first r.pr.ring
  oneHigh : highFrame r.pr.one.first r.pr.call0
  twoHigh : highFrame r.pr.two.first r.pr.call1
  fixedMark : ∀ l j, j < Attached.count l →
    Signer.PackValue.triple s.mem (HeadTrail.fieldOf l + j) =
      OwnerCodec.bytes (Attached.markValue l (r.pr.first (Attached.lower l)) j)
  nonce : ∀ l, (r.wire.leafNonce l).val = (nonces r.pr l).toNat
  quotient : ∀ l, (r.wire.leaf l).val = labels r.pr l / newCT l.val
  bound : ∀ l, labels r.pr l < Verifier.LayerCheck.radix l
  target : ∀ l, (HeadTrail.targetState r.pr l).getMem 0x18f0 =
    BitVec.ofNat 64 (labels r.pr l % newCT l.val)

theorem Retained.nonceInput (r : Retained x d w z s i) :
    ∀ l : Fin 4, (r.wire.leafNonce l).val =
      (Signer.PackValue.triple s.mem (134+l.val)).toNat := by
  apply HeadTrail.four <;> rfl

theorem Retained.labelInput (r : Retained x d w z s i) :
    ∀ l : Fin 4, (r.wire.leaf l).val =
      (Signer.PackValue.triple s.mem (140+l.val)).toNat := by
  apply HeadTrail.four <;> rfl

theorem Front.keptHead {h : Stores.Owner.Height} {c : ℕ → ℕ}
    (f : Front x d w y u z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (k : Held a b s t) (p : Roots h c s t)
    (reads : OfferReads x s) (dn : Done x.caller s i (x.h (query s)))
    (hit : i.getReg .x10 = 1) : ∃ r : Retained x d w z s i, KeptHead r := by
  obtain ⟨A,dig,pl,mk,idx⟩ := x.acceptedAt
  have g := f.physicalOffer launch k p reads dn hit
  obtain ⟨pr,c2,ring,trail,data,stages,lower⟩ := f.headPrior launch ready
  have za : Span z a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame z a := fun q hq => f.pair.first.storage q (.inr hq)
  have last : Span a s := fun q lo hi => k.left q (by omega)
  have atS := (trail.move za frame).move last k.left.head
  let moved := ((pr.move za).move last).move g.done.path_span
  obtain ⟨o,src,uniq⟩ := g.actual moved launch.siblings lower
  have offer : Offer s i (profileIndex A) x.rowIndex x.h (CapIssue.salt x.entry x.h x.n) := by
    rw [idx,x.salt_eq]
    exact g
  have unique : ∀ path, Tail (profileIndex A) x.rowIndex
      (observed (profileIndex A) x.rowIndex s) i path → path = o.fields (profileIndex A) := by
    rw [idx]
    exact uniq
  let r : Retained x d w z s i :=
    ⟨A,dig,pl,mk,idx,x.reply_eq.trans dig,moved,o,c2,ring,src,offer,unique⟩
  refine ⟨r,⟨stages.two,stages.one,stages.zero,stages.pickTwo,stages.pickOne,stages.pickZero⟩,
    handBuffer trail.zero,handBuffer trail.one,handBuffer trail.two,
    fun l _ hj => atS.triple_mark l hj,?_,?_,?_,?_⟩
  · intro l
    rw [r.nonceInput,atS.nonce_value data.pads]
    revert l
    apply HeadTrail.four <;> rfl
  · intro l
    rw [r.labelInput,atS.carry_value data.pads]
    revert l
    apply HeadTrail.four <;> rfl
  · apply HeadTrail.four
    · exact data.first 0
    · exact data.first 1
    · exact data.first 2
    · exact data.first 3
  · apply HeadTrail.four
    · exact atS.target_newCT 0
    · exact atS.target_newCT 1
    · exact atS.target_newCT 2
    · exact atS.target_newCT 3

open Verifier.Reference.Selected (Columns Win tipPacket)
open Uniform2752.CountScreen (layer)
open Keygen.RootPackets (Pair)

theorem KeptHead.win {r : Retained x d w z s i} (kept : KeptHead r)
    {l : Fin 4} {P : Pair} {v : Uniform2752.CountScreen.Draw.Entry l.val} {Y : PairWrite.Ends}
    (decode : Uniform2752.CountScreen.Draw.decode l.val
      (Verifier.FirstPlain.bits x.h r.a l P) = some v)
    (covered : (layer l.val).Covers v.word)
    (carry : v.carry = labels r.pr l % newCT l.val)
    (cols : Columns x.h r.a r.wire l v Y) :
    Win x.h r.a r.wire l P v
      ((LeafAnswer.node l (evalWithAnswerFn x.h (tipPacket r.a r.wire l Y).run)).extractLsb' 0 128)
      (labels r.pr l) :=
  ⟨decode,covered,carry,kept.quotient l,kept.bound l,cols.tip⟩

#print axioms handBuffer
#print axioms Front.headPrior
#print axioms Retained.nonceInput
#print axioms Retained.labelInput
#print axioms Front.keptHead
#print axioms KeptHead.win
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
