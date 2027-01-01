import R9aMetadata2752
import SignHeadTransfer
import SignLogOwnerSearchPair2752
import SignLogA5Seek2752

/-! See R9aSeeks2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner.LogRows (alike paired heads_zero)
open Retry.A5 (FreshCounters seekHeaders)
open Issue (Prefix ownerStop)
open RingRows.Twin.Cross (toClear Admissible)
attribute [local irreducible] RingRows.price
variable {s t u v : MachineState} {p : Place} {a b : BitVec 256}
    {sa sb : Salt} {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark}

theorem initial {d : Stores.Owner.Height} (first : SearchStart d s u)
    (second : SearchStart d t v) (offer : OfferBase u v) : InitialPair d u v := by
  obtain ⟨_,l,x⟩ := first.installed
  obtain ⟨_,r,y⟩ := second.installed
  have packet := y.trans (offer.pos.trans x.symm)
  refine ⟨paired l r,fun _ lo hi => (alike l r lo hi).limit,?_,?_,?_,?_,packet⟩
  · intro j lo hi
    exact congrArg (BitVec.zeroExtend 64)
      ((r.innerAt j lo hi).modulus.trans (l.innerAt j lo hi).modulus.symm)
  · intro j lo hi
    have f := alike l r lo hi
    exact ⟨f.zero,f.other⟩
  · intro j hj i hi
    exact ⟨heads_zero l i hi j hj,heads_zero r i hi j hj⟩
  · exact r.position.trans (r.posCopy.symm.trans (packet.trans (l.posCopy.trans l.position.symm)))


structure SeekPair (h : Hash) (p : Place) (sa sb : Salt) (a b : BitVec 256)
    (s t u v : MachineState) : Prop where
  left : ∃ i, Prefix image h ownerStop s u i ∧ i ≤ 33688579
  right : ∃ j, Prefix image h ownerStop t v j ∧ j ≤ 33688579
  first : SearchStart (height p) s u
  second : SearchStart (height p) t v
  fstReady : Prepared p a sa u
  sndReady : Prepared p b sb v
  offer : OfferBase u v
  labels : SameLabels (height p).value.toNat u v
  fresh : FreshCounters u ∧ FreshCounters v
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height p) u ∧
    Stores.Owner.LogRows.JoinHeaders.Installed (height p) v
  inventory : InitialPair (height p) u v
  leftHigh : Retry.A5.highFrame s u
  rightHigh : Retry.A5.highFrame t v
  leftFields : Admissible (height p).value.toNat s → ∀ k, RingFields k u
  rightFields : Admissible (height p).value.toNat t → ∀ k, RingFields k v

theorem commonSeek (h : Hash) {entry : MachineState}
    (l : Primed p a sa s) (r : Primed p b sb t)
    (offer : OfferBase s t) (seed : Seeded entry s) (other : Seeded entry t) :
    ∃ u v, SeekPair h p sa sb a b s t u v := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨x,y,run⟩ := toClear (d := (height p).value.toNat) h
    ⟨l.pc,l.stack,congrArg BitVec.toNat l.height,l.parameters.caps⟩
    ⟨r.pc,r.stack,congrArg BitVec.toNat r.height,r.parameters.caps⟩
    lo hi offer.pos seed other
  obtain ⟨u,lu,fu,ku,ex,lc,lh,_⟩ := seekHeaders (d := height p) h l.parameters run.l
  obtain ⟨v,rv,fv,kv,ey,rc,rh,_⟩ := seekHeaders (d := height p) h r.parameters run.r
  have base := offer.seek fu.ready fv.ready
  have price := RingRows.LogCharge.price_bound lo hi
  obtain ⟨i,pre,bound⟩ := (run.left.trans lu).prefixRun
  obtain ⟨j,post,limit⟩ := (run.right.trans rv).prefixRun
  refine ⟨u,v,⟨i,pre,by omega⟩,⟨j,post,by omega⟩,fu,fv,l.seek fu.ready fu.storage,
    r.seek fv.ready fv.storage,base,run.labels.move hi ku kv,⟨lc,rc⟩,⟨lh,rh⟩,initial fu fv base,
    fun q hq => (ex q (.inr (.inr hq))).trans (run.leftHigh q hq),
    fun q hq => (ey q (.inr (.inr hq))).trans (run.rightHigh q hq),?_,?_⟩
  · intro good k i hi
    rw [ku.inputs.triple i (by omega)]
    exact run.leftFields good k i hi
  · intro good k i hi
    rw [kv.inputs.triple i (by omega)]
    exact run.rightFields good k i hi

#print axioms initial
#print axioms commonSeek
end Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
end
