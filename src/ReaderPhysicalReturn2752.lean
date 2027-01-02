import ReaderPhysicalFlags2752
import SignLogRetainedStamp2752

/-! ReaderPhysicalReturn2752.md. Read cache control at the typed return. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.OwnerOffer (Outside)
open PathWire (observed profile)
open Reveal.Opening (Row)
open Cache (Slot addrOf Hot)
open Live (OwnerView ownerIndex ownerRange routeHeight routeHeight_eq routeFacts ownerHalf)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-- Only height and callback completion are used below. See ReaderPhysicalReturnView2752. -/
structure ReturnView (x : Paid) (h : Height) (s i : MachineState) : Prop where
  height : h = Attached.Route.height x.p
  done : Stores.OwnerOffer.Callback.Done x.caller s i (x.h (Stores.OwnerOffer.query s))

namespace ReturnView
variable {x : Paid} {h : Height} {i s : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {K : Fin 4} {R m : ℕ}
    (hit : ReturnView x h s i) (view : OwnerView x A c L s)

include hit in
theorem flags (z : Slot h) : Hot s z ↔ Hot i z := by
  have keep := Cache.Keep.offer (∅ : Finset (Slot h)) hit.done.frame
  unfold Hot
  rw [keep.flags]

include hit in
theorem links (z : Slot h) (j : Bool) :
    Row.quarter.child s (addrOf z) j = Row.quarter.child i (addrOf z) j := by
  have keep := Cache.Keep.offer ({z} : Finset (Slot h)) hit.done.frame
  have mem := keep.body z (by simp) 48 (by decide)
  unfold Row.child Row.addr
  rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (Cache.cell z) s j,
    quarter_word32 (Cache.cell z) i j]
  exact congrArg (fun v => (extractWord32 v (if j then 1 else 0)).zeroExtend 64) mem.symm

include hit view
theorem tipChildren (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    let w := OwnerPath.chosen R m (observed K R s)
    Lower.children s w = Lower.children i w := by
  let ptr := OwnerPath.chosen R m (observed K R s)
  have atPtr := (view.allPairs size lt le).choose lt le
  obtain ⟨lo,hi,_⟩ := ownerRange lt le
  have bound : 0x104000 ≤ ptr.toNat ∧ ptr.toNat+32 ≤ 0x800000 :=
    atPtr.addressBound view.lane.layout (by omega) (by rw [← size]; exact hi)
  have big : 0x104000 ≤ (ptr+16).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have eq := hit.done.frame (ptr+16)
    ⟨by unfold Outside; omega,by omega,by omega,by intro e; rw [e] at big; exact absurd big (by decide)⟩
    (by intro e; rw [e] at big; exact absurd big (by decide))
  change Lower.children s ptr = Lower.children i ptr
  unfold Lower.children
  rw [eq]

theorem observedAt (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    observed K R s m = observed K R i m := by
  let D := OwnerPath.top (PathWire.owner K)
  suffices walk : ∀ n j : ℕ, j+n = D → observed K R s j = observed K R i j from
    walk (D-m) m (by unfold D; omega)
  intro n
  induction n with
  | zero =>
    intro j e
    have same : j = OwnerPath.top (PathWire.owner K) := e
    rw [same,PathWire.observed_top,PathWire.observed_top]
    exact Prod.ext (congrArg Stores.OwnerOffer.Snapshot.left hit.done.snapshot.symm)
      (congrArg Stores.OwnerOffer.Snapshot.right hit.done.snapshot.symm)
  | succ n ih =>
    intro j e
    have hj : j < OwnerPath.top (PathWire.owner K) := by unfold D at e; omega
    have prev := ih (j+1) (by omega)
    rw [← PathWire.observed_next hj,← PathWire.observed_next hj,
      hit.tipChildren view size lt (Nat.succ_le_of_lt hj)]
    unfold OwnerPath.chosen
    rw [prev]

theorem halfAt (o : Fin h.count) (u : Fin 2) :
    ownerHalf x.p s o.val u = ownerHalf x.p i o.val u := by
  have size : (routeHeight (profile x.p)).count = h.count := by rw [routeHeight_eq,hit.height]
  have lt := o.isLt
  rw [← size,(routeFacts (profile x.p)).2.1] at lt
  have prev := hit.observedAt view size lt (Nat.zero_le _)
  dsimp only [ownerHalf]
  rw [hit.tipChildren view size lt (Nat.zero_le _)]
  unfold OwnerPath.chosen
  rw [prev]

#print axioms flags
#print axioms links
#print axioms tipChildren
#print axioms observedAt
#print axioms halfAt
end ReturnView

namespace CallbackAt
variable {x : Paid} {h : Height} {a b i s : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {K : Fin 4} {R m : ℕ}
    (hit : CallbackAt x a b i s h A c L) (view : OwnerView x A c L s)

include hit in
theorem flags (z : Slot h) : Hot s z ↔ Hot i z :=
  (show ReturnView x h s i from ⟨hit.height, hit.done⟩).flags z

include hit in
theorem links (z : Slot h) (j : Bool) :
    Row.quarter.child s (addrOf z) j = Row.quarter.child i (addrOf z) j :=
  (show ReturnView x h s i from ⟨hit.height, hit.done⟩).links z j

include hit view
theorem tipChildren (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    let w := OwnerPath.chosen R m (observed K R s)
    Lower.children s w = Lower.children i w :=
  (show ReturnView x h s i from ⟨hit.height, hit.done⟩).tipChildren view size lt le

theorem observedAt (size : (routeHeight K).count = h.count)
    (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1))
    (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    observed K R s m = observed K R i m :=
  (show ReturnView x h s i from ⟨hit.height, hit.done⟩).observedAt view size lt le

theorem halfAt (o : Fin h.count) (u : Fin 2) :
    ownerHalf x.p s o.val u = ownerHalf x.p i o.val u :=
  (show ReturnView x h s i from ⟨hit.height, hit.done⟩).halfAt view o u

#print axioms flags
#print axioms links
#print axioms tipChildren
#print axioms observedAt
#print axioms halfAt
end CallbackAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Reached)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live (ownerHalf)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Hot addrOf halfSlot)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {p : P} {sk : SecretKey} {q : Hash} {r s : Snapshot p} {i : MachineState}

structure Snapshot.Returns (r : Snapshot p) (i : MachineState) : Prop where
  flags : ∀ (o : Owner p) (j : Fin 70),
    Hot (d := r.height) r.after (r.owner o,j) ↔ Hot (d := r.height) i (r.owner o,j)
  links : ∀ (o : Owner p) (u : Fin 2) (k : Fin 25) (b : Bool),
    Hot r.after (halfSlot (r.owner o) u k) →
    Row.quarter.child r.after (addrOf (halfSlot (r.owner o) u k)) b =
    Row.quarter.child i (addrOf (halfSlot (r.owner o) u k)) b
  roots : ∀ o u, r.pointer o u = ownerHalf p i o.val u

theorem Snapshot.returnRun (real : r.Realized sk q) :
    ∃ (x : Paid) a i t, x.sk = sk ∧ x.h = q ∧ x.p = p ∧ Reached x a i t ∧ r.Returns i := by
  obtain ⟨_,_,x,a,b,i,A,c,key,hsh,pos,hit,view,_⟩ := real
  obtain ⟨_,t,_,run⟩ := hit.run
  refine ⟨x,a,i,t,key,hsh,pos,run,fun o j => hit.flags (r.owner o,j),
    fun o u k b _ => hit.links (halfSlot (r.owner o) u k) b,?_⟩
  intro o u
  have eq := hit.halfAt view (r.owner o) u
  rw [pos] at eq
  exact eq

theorem Snapshot.returnOfRealized (real : r.Realized sk q) :
    ∃ i, r.Returns i ∧ _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Typed i := by
  obtain ⟨_,_,i,_,_,_,_,reach,out⟩ := Snapshot.returnRun real
  exact ⟨i,out,reach.typed⟩

theorem Snapshot.Returns.same (x : r.Returns i) (y : s.Returns i) : r.SameFlags s := by
  have flags (o : Owner p) (j : Fin 70) := (x.flags o j).trans (y.flags o j).symm
  refine ⟨flags,?_,fun o u => (x.roots o u).trans (y.roots o u).symm⟩
  intro o u k hot b
  have other := (flags o (halfSlot (r.owner o) u k).2).mp hot
  exact (x.links o u k b hot).trans (y.links o u k b other).symm

theorem Vectors.controlOfReturn {a b : Reading p}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (x : a.2.2.Returns i) (y : b.2.2.Returns i) :
    Vectors.SameControl a b :=
  Vectors.controlOfFlags left right (x.same y)

open _root_.Alias29.U2752.SignerLog (image)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix ownerStop)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (typedOnCommon)

theorem Vectors.controlOfTraces {a b : Reading p} {j start : MachineState}
    {n m : ℕ} {qs rs : List Query}
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image a.2.1 ownerStop start i n)
    (v : Prefix image b.2.1 ownerStop start j m)
    (tu : TracePrefix a.2.1 ownerStop start i n qs)
    (tv : TracePrefix b.2.1 ownerStop start j m rs)
    (eq : ∀ q ∈ qs, q ∈ rs → a.2.1 q = b.2.1 q)
    (left : a.2.2.Realized a.1 a.2.1)
    (right : b.2.2.Realized b.1 b.2.1) :
    Vectors.SameControl a b := by
  have same := (typedOnCommon u v tu tv ti tj eq).1
  subst j
  exact Vectors.controlOfReturn left right l r

#print axioms Vectors.controlOfTraces
#print axioms Snapshot.returnRun
#print axioms Snapshot.returnOfRealized
#print axioms Snapshot.Returns.same
#print axioms Vectors.controlOfReturn
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
