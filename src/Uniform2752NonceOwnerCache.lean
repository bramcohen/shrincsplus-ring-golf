import Uniform2752NonceOwnerObserved

/-! See ReaderOwnerCache2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer.Callback (Done)
open Cache (Slot addrOf Unchanged)
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {h : Height} {s v i : MachineState} {x : Paid} {z : Slot h}

theorem ReturnedOffer.sameCache (out : ReturnedOffer x v i)
    (done : Done x.caller s i (x.h (Stores.OwnerOffer.query s))) (u : Slot h) :
    Unchanged v s u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := out
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,chosen⟩ := sel
  have a := (Cache.Keep.offer ({u} : Finset (Slot h)) chosen.done.frame).body u (by simp)
  have b := (Cache.Keep.offer ({u} : Finset (Slot h)) done.frame).body u (by simp)
  exact fun k hk => (b k hk).symm.trans (a k hk)

theorem Cache.Unchanged.links (a : Unchanged v s z) (b : Bool) :
    Row.quarter.child v (addrOf z) b = Row.quarter.child s (addrOf z) b := by
  unfold Row.child Row.addr
  rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (Cache.cell z) v b,
    quarter_word32 (Cache.cell z) s b]
  exact congrArg (fun w => (extractWord32 w (if b then 1 else 0)).zeroExtend 64)
    (a 48 (by decide)).symm

theorem Cache.Unchanged.nonce (a : Unchanged v s z) :
    v.getWord32 (addrOf z+48) = s.getWord32 (addrOf z+48) := by
  have word (t : MachineState) :
      t.getWord32 (addrOf z+48) = extractWord32 (t.getMem (addrOf z+48)) 0 := by
    have read := quarter_word32 (Cache.cell z) t false
    simp only [Bool.false_eq_true,if_false,BitVec.add_zero] at read
    exact read
  rw [word v,word s,a 48 (by decide)]

#print axioms ReturnedOffer.sameCache
#print axioms Cache.Unchanged.links
#print axioms Cache.Unchanged.nonce
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid OrdinaryRows Front Retained CallbackAt ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (History)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Reached)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead (TreeEq InTree)

structure Snapshot.AtOffer {p : P} (r : Snapshot p) (x : Paid) (v i : MachineState) : Prop where
  place : x.p = p
  real : r.Realized x.sk x.h
  rows : OrdinaryRows x r.before
  run : ∃ a b A c, CallbackAt x a b i r.after r.height A c r.kept ∧
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.OwnerView x A c r.kept r.after ∧ Reached x a i i
  tree : TreeEq (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D x) v r.after
  safe : InTree (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D x) v
  cache : ∀ z : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache.Slot r.height, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache.Unchanged v r.after z

theorem snapshotAtOffer {x : Paid} {v t : MachineState} (receipt : ReturnedOffer x v t) :
    ∃ r : Snapshot x.p, r.AtOffer x v t := by
  obtain ⟨d,w,_,z,_,_,_,_,ret,_⟩ := receipt.keptHead
  obtain ⟨a,b,i,j,hit,modelRun,run⟩ := receipt.pairedHit
  have back := run.exactReturn
  subst t
  obtain ⟨h,A,c,L,s,other,eq,view,held,roots,reads,done,yes,book,otherDone,ok⟩ := hit
  have keep : CallbackAt x a b i s h A c L :=
    ⟨eq,⟨v,i,receipt,run⟩,⟨other,j,held,roots,book,otherDone,ok,modelRun⟩,reads,done,yes⟩
  obtain ⟨before,hist,ordinary,_⟩ := view.origins.history
  let H := BitVec.ofNat 64 (256 * _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos x.p + 231)
  have tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header x.p H := by
    have bound := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos_lt x.p
    unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header H
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have size : (width x.p).owners = h.count := eq.symm ▸ snapshotSize x.p
  have count : h.count = 2^(_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D x+1) := by
    rw [eq,← _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.routeHeight_eq]
    exact (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.routeFacts (_root_.Alias29.U2752.Signer.Scan.PathWire.profile x.p)).2.1
  have stable := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.after done (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.inside view count)
  have actual := receipt.ownerTrees.1
  exact ⟨⟨h,size,before,s,H,L⟩,rfl,
    ⟨tag,hist,x,a,b,i,A,c,rfl,rfl,rfl,keep,view,ordinary,d,w,z,v,i,⟨ret⟩⟩,
    ordinary,⟨a,b,A,c,keep,view,run⟩,actual.trans stable.symm,
    (receipt.ownerTrees.2.1.copy actual.symm),receipt.sameCache done⟩

#print axioms snapshotAtOffer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
