import R9aInventory2752
import SignLogUpperStartup2752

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
open Retry.A5 (FreshCounters seekQuiet)
open Issue (Prefix ownerStop)
open RingRows.Twin.Cross (toClear)
attribute [local irreducible] RingRows.price
variable {s t u v : MachineState} {p : Place} {a b : BitVec 256}
    {sa sb : Salt} {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark}

open Alias29.Images.FieldTree (Node)
open InstalledRows (mask)

def entered (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (y : ℕ) :=
  (ownerStart v sa a p y).setPC 0x69cc

theorem offerBase (v : MachineState) (sa sb : Salt) (y : ℕ)
    (l : pick mark a = some p) (r : pick mark b = some p) :
    OfferBase (entered v sa a p y) (entered v sb b p y) := by
  obtain ⟨al,dl⟩ := pay_args v sa a p
  obtain ⟨ar,dr⟩ := pay_args v sb b p
  have x := Stores.decoded' (t := pay v sa a p) rfl rfl (paid_decode v sa a p).1 al l dl
  have z := Stores.decoded' (t := pay v sb b p) rfl rfl (paid_decode v sb b p).1 ar r dr
  exact ⟨z.first.trans x.first.symm,z.packed.trans x.packed.symm,rfl⟩

structure BothSeeks (f : Hash) (v : MachineState) (p : Place) (y : ℕ)
    (sa sb : Salt) (a b : BitVec 256) (u w : MachineState) : Prop where
  pair : SeekPair f p sa sb a b (entered v sa a p y) (entered v sb b p y) u w
  left : ∃ i, Prefix image f ownerStop (ownerStart v sa a p y) u i ∧ i ≤ 33688580
  right : ∃ j, Prefix image f ownerStop (ownerStart v sb b p y) w j ∧ j ≤ 33688580

theorem fromStartup (f : Hash) (top : OwnerStartup sk m h) (sa sb : Salt) (y : ℕ)
    (l : pick mark a = some p) (r : pick mark b = some p) :
    ∃ u w, BothSeeks f (evalWithAnswerFn h (startup sk m)) p y sa sb a b u w := by
  let v := evalWithAnswerFn h (startup sk m)
  obtain ⟨_,left⟩ := top.primed sa y l
  obtain ⟨_,right⟩ := top.primed sb y r
  have seed : Seeded v v := fun _ _ => rfl
  have x : Seeded v (entered v sa a p y) := owner_seed seed sa a p y
  have z : Seeded v (entered v sb b p y) := owner_seed seed sb b p y
  obtain ⟨u,w,pair⟩ := commonSeek f left right (offerBase v sa sb y l r) x z
  obtain ⟨i,pre,hi⟩ := pair.left
  obtain ⟨j,post,hj⟩ := pair.right
  exact ⟨u,w,pair,⟨_,(owner_jump (ownerStart v sa a p y) f rfl).trans pre,by omega⟩,
    ⟨_,(owner_jump (ownerStart v sb b p y) f rfl).trans post,by omega⟩⟩

theorem fromReturned {pair : Node × Node} {tree : MachineState}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (sa sb : Salt) (l : pick mark a = some p) (r : pick mark b = some p) :
    ∃ u w, BothSeeks (mask p h) (evalWithAnswerFn h (launch sk m)) p
      ((S sk m sa a).r1 h p).2.2 sa sb a b u w := by
  obtain ⟨frame,room,safe,span⟩ := boot.boot
  have start := (frame.front room safe span root).2
  rw [start.launch_eq.1]
  exact fromStartup _ (owner_startup frame room span) sa sb _ l r

#print axioms entered

#print axioms offerBase
#print axioms fromStartup
#print axioms fromReturned
end Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
end
