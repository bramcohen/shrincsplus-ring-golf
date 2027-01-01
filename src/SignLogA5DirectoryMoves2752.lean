import SignLogA5DirectoryRegions2752

/-! See SignLogA5Directory2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.Heap (baseAt menu_update)
variable {L M : Finset (Slot h)} {a : BitVec 256} {b d : MachineState}

theorem Descriptors.head (f : Descriptors h p s t) (child : j = 2 ∨ j = 3) :
    headPtr t j = headPtr s j := by
  have size : 3 < h.count := by cases h <;> decide
  exact BitVec.eq_of_toNat_eq (f.limits _ (by omega) (by omega))

theorem Directory.advance (dir : Directory A c s t) (f : Descriptors h p s t)
    (more : ∀ k, c k ≤ e k) (left : Transfer h s u)
    (one : ∀ k, k = 2 ∨ k = 3 → Reads A c k (headPtr s k) s u)
    (two : ∀ k, k = 2 ∨ k = 3 → Reads A c k (headPtr t k) t v) :
    Directory A e u v := by
  have size : 3 < h.count := by cases h <;> decide
  refine dir.move more (fun j child =>
    BitVec.eq_of_toNat_eq (left.limit (i := j) (by omega) (by omega))) one ?_
  intro k child
  rw [← f.head child]
  exact two k child

theorem Directory.pending {D : MenuRelation} (dir : Directory A c b d) (f : Descriptors h p b d)
    (st : StagedFor D h A c L p j b d s t a) (left : Spacing h b) (right : Spacing h d) :
    Directory A c s t :=
  dir.advance f (fun _ => le_rfl) st.left.transfer (fun _ hj => st.left.reads left hj)
    (fun _ hj => st.right.reads right hj)

theorem Directory.deep (dir : Directory A c s t) (f : Descriptors h p s t)
    (left : Spacing h s) (right : Spacing h t) (deep : 4 ≤ j)
    (l : Returned h A c s u j n k) (r : Returned h A c t v j n k) :
    Directory A (bump c j 1) u v := by
  obtain ⟨_,_,_,one⟩ := l.write
  obtain ⟨_,_,_,two⟩ := r.write
  exact dir.advance f (by intro i; unfold bump; split <;> omega)
    (Transfer.update h l.update one.stable l.tree)
    (fun _ hj => one.reads left deep hj) (fun _ hj => two.reads right deep hj)

theorem Directory.tip (dir : Directory A c s t) (f : Descriptors h p s t)
    (book : Book A c L s t) (la : OfferAt p s)
    {oracle second : Hash} {len : ℕ} (walk : OwnerWalkFor oracle second p s t u v len)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (l : AtTip h c s j) (r : AtTip h c t j)
    (out : Append.ExtendedFor oracle second M s t u v h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) :
    Directory A (bump c j 1) u v := by
  have := width h
  obtain ⟨_,_,one,two,_⟩ := out.calls
  have up := menu_update (j := j) (by omega) (l.entry book.left leaf hi).1 one
  have packet := one.position.trans (BitVec.eq_of_toNat_eq (la.pos.trans f.left.tree.symm))
  exact dir.advance f (by intro i; unfold bump; split <;> omega)
    (Transfer.update h up walk.left packet) (fun _ hj => l.reads book.left leaf hi one hj)
    (fun _ hj => r.reads book.right leaf hi two hj)

theorem Directory.scan (dir : Directory A c s t) (layout : Layout h A c s)
    (hi : j < 128) (l : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Change (Deep.linked h s) u j) (r : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Change (Deep.linked h t) v j) :
    Directory A c u v := by
  have size : 3 < h.count := by cases h <;> decide
  exact dir.high layout (fun k child =>
    BitVec.eq_of_toNat_eq ((Transfer.scan hi l).limit (i := k) (by omega) (by omega)))
    (fun z hz => l.outside hi z (by omega)) (fun z hz => r.outside hi z (by omega))

theorem Directory.off (dir : Directory A c s t) (layout : Layout h A c s)
    (l : OffCursor s u) (r : OffCursor t v) : Directory A c u v :=
  dir.high layout (fun k child => l.field (by omega) 8 (.inl rfl))
    (fun z hz => l z (by rintro rfl; exact absurd hz (by decide)))
    (fun z hz => r z (by rintro rfl; exact absurd hz (by decide)))

#print axioms Descriptors.head
#print axioms Directory.advance
#print axioms Directory.pending
#print axioms Directory.deep
#print axioms Directory.tip
#print axioms Directory.scan
#print axioms Directory.off
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
