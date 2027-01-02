import ReaderPhysicalReturn2752

/-! ReaderPhysicalPaired2752.md. Copy the observed links through the right callback. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer (Outside query)
open Stores.OwnerOffer.Callback (Done)
open PathWire (observed profile)
open Reveal.Opening (Row)
open Cache (Slot addrOf Hot)
open Live (OwnerView ownerIndex ownerRange routeHeight routeHeight_eq routeFacts ownerHalf
  Book At RowCopy)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

structure PeerView (x : Paid) (h : Height) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t j : MachineState) : Prop where
  size : h = Attached.Route.height x.p
  view : OwnerView x A c L s
  roots : Roots h c s t
  book : Book A c L s t
  done : Done x.caller t j (x.h (query t))

namespace PeerView
variable {x : Paid} {h : Height} {s t j : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {K : Fin 4} {R m : ℕ}
    (peer : PeerView x h A c L s t j)
include peer

theorem flags (z : Slot h) : Hot s z ↔ Hot j z := by
  have keep := Cache.Keep.offer L peer.done.frame
  have same := (peer.book.cache.left z).trans (peer.book.cache.right z).symm
  unfold Hot at same ⊢
  rw [keep.flags]
  exact same

theorem links (z : Slot h) (high : 20 ≤ z.2.val) (hot : Hot s z) (b : Bool) :
    Row.quarter.child s (addrOf z) b = Row.quarter.child j (addrOf z) b := by
  have mem := (peer.book.cache.left z).mp hot
  obtain ⟨_,_,_,a,d⟩ := (peer.book.cache.live z mem).children high b
  refine (a.trans d.symm).trans ?_
  have keep := Cache.Keep.offer L peer.done.frame
  have eq := keep.body z mem 48 (by decide)
  unfold Row.child Row.addr
  rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (Cache.cell z) t b,
    quarter_word32 (Cache.cell z) j b]
  exact congrArg (fun v => (extractWord32 v (if b then 1 else 0)).zeroExtend 64) eq.symm

theorem copied {n : ℕ} {ptr : BitVec 64} (atPtr : At A c n ptr)
    (lo : 1 ≤ n) (hi : n < 2*h.count) :
    Lower.children s ptr = Lower.children j ptr := by
  have bound := atPtr.addressBound peer.book.left lo hi
  have big : 0x104000 ≤ (ptr+16).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have eq := peer.done.frame (ptr+16)
    ⟨by unfold Outside; omega,by omega,by omega,by intro e; rw [e] at big; exact absurd big (by decide)⟩
    (by intro e; rw [e] at big; exact absurd big (by decide))
  have last : Lower.children t ptr = Lower.children j ptr := by
    unfold Lower.children
    rw [eq]
  refine Eq.trans ?_ last
  obtain ⟨k,lt,rfl⟩ := atPtr
  have cell := peer.book.rows n lo hi k lt
  obtain ⟨al,_,_,cap⟩ := peer.book.left.span lo hi lt
  have copy : RowCopy s t (A n+32*k) := by
    refine ⟨cell.low,cell.high,cell.label,?_⟩
    intro e he
    obtain ⟨_,_,l,r⟩ := cell.links e he
    exact r.trans l.symm
  exact (copy.children al cap).symm

theorem tipChildren (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    let w := OwnerPath.chosen R m (observed K R s)
    Lower.children s w = Lower.children j w := by
  have atPtr := (peer.view.allPairs size lt le).choose lt le
  obtain ⟨lo,hi,_⟩ := ownerRange lt le
  exact peer.copied atPtr (by omega) (by rw [← size]; exact hi)

theorem observedAt (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    observed K R s m = observed K R j m := by
  let D := OwnerPath.top (PathWire.owner K)
  suffices walk : ∀ n k : ℕ, k+n = D → observed K R s k = observed K R j k from
    walk (D-m) m (by unfold D; omega)
  intro n
  induction n with
  | zero =>
    intro k e
    have same : k = OwnerPath.top (PathWire.owner K) := e
    rw [same,PathWire.observed_top,PathWire.observed_top]
    exact Prod.ext (peer.roots.left.symm.trans
      (congrArg Stores.OwnerOffer.Snapshot.left peer.done.snapshot.symm))
      (peer.roots.right.symm.trans
      (congrArg Stores.OwnerOffer.Snapshot.right peer.done.snapshot.symm))
  | succ n ih =>
    intro k e
    have hk : k < OwnerPath.top (PathWire.owner K) := by unfold D at e; omega
    have prev := ih (k+1) (by omega)
    rw [← PathWire.observed_next hk,← PathWire.observed_next hk,
      peer.tipChildren size lt (Nat.succ_le_of_lt hk)]
    unfold OwnerPath.chosen
    rw [prev]

theorem halfAt (o : Fin h.count) (u : Fin 2) :
    ownerHalf x.p s o.val u = ownerHalf x.p j o.val u := by
  have size : (routeHeight (profile x.p)).count = h.count := by rw [routeHeight_eq,peer.size]
  have lt := o.isLt
  rw [← size,(routeFacts (profile x.p)).2.1] at lt
  have prev := peer.observedAt size lt (Nat.zero_le _)
  dsimp only [ownerHalf]
  rw [peer.tipChildren size lt (Nat.zero_le _)]
  unfold OwnerPath.chosen
  rw [prev]

#print axioms flags
#print axioms links
#print axioms copied
#print axioms tipChildren
#print axioms observedAt
#print axioms halfAt
end PeerView
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog (image)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (permitted)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid PeerView ModelRun model ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (halfSlot)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix ownerStop)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {p : P} {r : Snapshot p} {sk : SecretKey} {q : Hash}

theorem Snapshot.ForPaid.peer {x : Paid} (shot : r.ForPaid x) (pos : x.p = p) :
    ∃ j, ModelRun x j ∧ r.Returns j := by
  obtain ⟨a,b,i,A,c,hit,view⟩ := shot
  obtain ⟨t,j,_,roots,book,done,_,run⟩ := hit.peer
  have peer : PeerView x r.height A c r.kept r.after t j :=
    ⟨hit.height,view,roots,book,done⟩
  refine ⟨j,run,fun o u => peer.flags (r.owner o,u),?_,?_⟩
  · intro o u k side hot
    exact peer.links (halfSlot (r.owner o) u k) (by simp only [halfSlot]; omega) hot side
  · intro o u
    have eq := peer.halfAt (r.owner o) u
    rw [pos] at eq
    exact eq

theorem Snapshot.peerReturn (real : r.Realized sk q) :
    ∃ (x : Paid) j, x.sk = sk ∧ x.h = q ∧ x.p = p ∧ (∃ v t, ReturnedOffer x v t) ∧ ModelRun x j ∧ r.Returns j := by
  obtain ⟨_,_,x,a,b,i,A,c,key,hsh,pos,hit,view,_⟩ := real
  obtain ⟨v,last,out,_⟩ := hit.run
  have shot : r.ForPaid x := ⟨a,b,i,A,c,hit,view⟩
  obtain ⟨j,run,ret⟩ := shot.peer pos
  exact ⟨x,j,key,hsh,pos,⟨v,last,out⟩,run,ret⟩

#print axioms Snapshot.ForPaid.peer

def modelEntry (x : Paid) := model x (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result x .ht0).2.2

structure ModelTrace (a : Reading p) (start : MachineState) (qs : List Query) : Prop where
  origin : ∃ x : Paid, x.sk = a.1 ∧ x.h = a.2.1 ∧ x.p = p ∧ start = modelEntry x ∧
    ∃ v t, ReturnedOffer x v t
  allowed : ∀ u ∈ qs, permitted (.leaf p) u
  reached : ∃ j n, a.2.2.Returns j ∧ Typed j ∧
    Prefix image a.2.1 ownerStop start j n ∧ TracePrefix a.2.1 ownerStop start j n qs

theorem modelTraceOfRealized {a : Reading p} (real : a.2.2.Realized a.1 a.2.1) :
    ∃ start qs, ModelTrace a start qs := by
  obtain ⟨x,j,key,hsh,pos,out,⟨typed,n,⟨path,qs,trace,allowed⟩,_⟩,ret⟩ := Snapshot.peerReturn real
  rw [hsh] at path trace
  rw [pos] at allowed
  exact ⟨modelEntry x,qs,⟨x,key,hsh,pos,rfl,out⟩,fun q mem => (allowed q mem).1,j,n,ret,typed,path,trace⟩

theorem Vectors.controlOfModel {a b : Reading p} {start : MachineState} {qs rs : List Query}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : ModelTrace a start qs) (r : ModelTrace b start rs)
    (eq : ∀ u ∈ qs, u ∈ rs → a.2.1 u = b.2.1 u) :
    Vectors.SameControl a b := by
  obtain ⟨_,_,x,tx,px,ux⟩ := l.reached
  obtain ⟨_,_,y,ty,py,uy⟩ := r.reached
  exact Vectors.controlOfTraces x y tx ty px py ux uy eq left right

#print axioms Snapshot.peerReturn
#print axioms modelTraceOfRealized
#print axioms Vectors.controlOfModel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
