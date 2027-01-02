import R9aStart2752
import SignLogA5DescriptorReach2752
import SignLogA5FirstOwner2752

/-! See R9aContext2752.md. -/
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

open Retry.A5
open Alias29.U2752.LogCap (HasCounts)
open Alias29.Images.FieldTree (Node)
variable {f : Hash} {w : MachineState} {y : ℕ}

theorem seekOffer (start : SearchStart (height p) (entered v sa a p y) u)
    (pickA : pick mark a = some p) : OfferAt p u := by
  obtain ⟨args,word⟩ := pay_args v sa a p
  have d := Stores.decoded' (t := pay v sa a p) rfl rfl (paid_decode v sa a p).1 args pickA word
  constructor
  · rw [start.ready.fields 4328 (by decide) (by decide)]
    change ((ownerStart v sa a p y).getMem 4328).toNat = _
    rw [ownerStart,install_low _ _ _ _ _ (by decide),d.first,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := p.1.isLt; omega)]
  · rw [start.ready.fields 4320 (by decide) (by decide)]
    change ((ownerStart v sa a p y).getMem 4320).toNat = _
    rw [ownerStart,install_low _ _ _ _ _ (by decide),packed_pos d,SignerLog.Keys.pos,Packets.pos]
    omega

theorem BothSeeks.offers (run : BothSeeks f v p y sa sb a b u w)
    (pickA : pick mark a = some p) : OfferAt p u ∧ OfferAt p w := by
  have l := seekOffer run.pair.first pickA
  exact ⟨l,(congrArg BitVec.toNat run.pair.offer.tag).trans l.tag,
    (congrArg BitVec.toNat run.pair.offer.pos).trans l.pos⟩

theorem BothSeeks.context (run : BothSeeks f v p y sa sb a b u w)
    (pickA : pick mark a = some p) : Live.Context (height p) p u w := by
  obtain ⟨l,r⟩ := run.offers pickA
  have i := run.pair.inventory
  exact ⟨⟨Live.firstFixed run.pair.first run.pair.headers.1 l,
    Live.firstFixed run.pair.second run.pair.headers.2 r,
    fun j lo hi => congrArg BitVec.toNat (i.limits j lo hi),
    Live.rootAt run.pair.first,i.divisors⟩,run.menuData⟩

theorem BothSeeks.vacant (run : BothSeeks f v p y sa sb a b u w) :
    Vacant (height p) u ∧ Vacant (height p) w :=
  ⟨Retry.A5.vacant run.pair.first (fun j lo hi => (run.pair.inventory.cursors j lo hi).1),
   Retry.A5.vacant run.pair.second (fun j lo hi => (run.pair.inventory.cursors j lo hi).2)⟩

#print axioms seekOffer
#print axioms BothSeeks.offers
#print axioms BothSeeks.context
#print axioms BothSeeks.vacant
end Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
end
