import SignLogOwnerPrimed2752
import SignLogOwnerSelection2752
import SignPathSelectors

/-! Preserve the header and the offer fields through menu construction.
The refusal counter is not among them. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (AtSeek)
open Stores.RingMeta (SameInputs)
open Stores.OwnerOffer (OfferCells)
open Stores.OwnerOffer.Callback (Veto)
open Attached.Route (OwnerInputs Ring)
open PathWire (Header profile ownerRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure OfferBase (s t : MachineState) : Prop where
  tag : t.getMem 4328 = s.getMem 4328
  pos : t.getMem 4320 = s.getMem 4320
  target : t.getMem 0x18f0 = s.getMem 0x18f0

structure Prepared (p : Place) (a : BitVec 256) (sa : Salt) (s : MachineState) : Prop where
  header : Header s
  buffers : Buffers (profile p) (ownerRow a (profile p)) s
  salt : SaltWords sa s

variable {s t u v d old : MachineState} {p : Place} {a : BitVec 256} {sa : Salt}
  {mark : Mark} {n k target : ℕ} {height : Stores.Owner.Height}

theorem Primed.seek (f : Primed p a sa s) (ready : AtSeek height s t)
    (storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) :
    Prepared p a sa t := by
  refine ⟨Header.of_seek ready (f.table.transfer ?_),f.slots.seek ready storage,f.salt.seek storage⟩
  intro x lo _
  exact storage x (.inl (.inl (.inr (.inr (by omega)))))

theorem Prepared.move (f : Prepared p a sa s) (keep : OwnerInputs s t) : Prepared p a sa t := by
  refine ⟨f.header.move (f.header.table.transfer ?_) ?_,f.buffers.menu keep,
    (keep 0x70000 (by decide)).trans f.salt.lo,(keep 0x70008 (by decide)).trans f.salt.hi,
    (keep 0x70010 (by decide)).trans f.salt.pad⟩
  · intro x lo _
    exact keep x (by omega)
  · intro x hx
    apply keep
    rcases hx with rfl|rfl <;> decide

private theorem installed_base (s t : MachineState) (target cursor : ℕ) (pc : Word)
    (same : SameInputs s (install t target cursor pc))
    (tag : t.getMem 4328 = s.getMem 4328) (eq : readTarget s = target) :
    OfferBase s ((install t target cursor pc).setPC 0x69cc) := by
  refine ⟨(install_low t target cursor pc 4328 (by decide)).trans tag, same.packedPos, ?_⟩
  change BitVec.ofNat 64 target = s.getMem 0x18f0
  rw [← eq,readTarget,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem base_of_ring (ring : Ring retryExtra old d p n k s)
    (same : SameInputs s (ownerStart v sa a p target))
    (pick : Uniform2752.Digest.pick mark a = some p) (eq : readTarget s = target) :
    OfferBase s ((ownerStart v sa a p target).setPC 0x69cc) := by
  obtain ⟨args,digest⟩ := pay_args v sa a p
  have coords := Stores.decoded' (t := pay v sa a p) rfl rfl (paid_decode v sa a p).1 args pick digest
  unfold ownerStart at same ⊢
  exact installed_base _ _ _ _ _ same (coords.first.trans
    ((ring.fields 4328 (by unfold Attached.Route.Fields; decide)).trans ring.coords.first).symm) eq

theorem OfferBase.seek (f : OfferBase s t) (l : AtSeek height s u) (r : AtSeek height t v) :
    OfferBase u v := by
  refine ⟨?_,?_,?_⟩
  · rw [r.fields 4328 (by decide) (by decide),l.fields 4328 (by decide) (by decide),f.tag]
  · rw [r.fields 4320 (by decide) (by decide),l.fields 4320 (by decide) (by decide),f.pos]
  · rw [r.saved 0x18f0 (by decide) (by decide) (by decide),l.saved 0x18f0 (by decide) (by decide) (by decide),f.target]

theorem OfferBase.move (f : OfferBase s t) (l : OwnerInputs s u) (r : OwnerInputs t v) :
    OfferBase u v :=
  ⟨(r 4328 (by decide)).trans (f.tag.trans (l 4328 (by decide)).symm),
   (r 4320 (by decide)).trans (f.pos.trans (l 4320 (by decide)).symm),
   (r 0x18f0 (by decide)).trans (f.target.trans (l 0x18f0 (by decide)).symm)⟩

theorem OfferBase.offer (f : OfferBase s t)
    (left : PathWire.words t (s.getReg .x17) = PathWire.words s (s.getReg .x17))
    (right : PathWire.words t (s.getReg .x18) = PathWire.words s (s.getReg .x18))
    (veto : Veto t ↔ Veto s) : OfferCells s t :=
  ⟨f.tag,f.pos,left,right,f.target,veto⟩

#print axioms Primed.seek
#print axioms Prepared.move
#print axioms base_of_ring
#print axioms OfferBase.seek
#print axioms OfferBase.move
#print axioms OfferBase.offer
end Alias29.U2752.SignerLog.Scan.TargetStages
