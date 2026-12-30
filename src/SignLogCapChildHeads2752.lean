import SignLogCapChildPool2752
import SignLogCapForest2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
set_option autoImplicit false
variable {H : Nat} (L : Layout H) {i : Nat}

def limit (i : Nat) := BitVec.ofNat 64 (L.base i + 32 * L.cap i)

theorem limit_room (hi : 2 ≤ i) (cap : L.cap i = 12250) :
    0x104000 ≤ L.base i ∧ L.base i + 32*12250 + 512 ≤ 0x800000 ∧ L.base i % 8 = 0 := by
  have last : 0x104000 + 72 * slotsF H < 0x800000 := by
    rcases L.height with rfl | rfl | rfl
    · exact storage_end.1
    · exact storage_end.2.1
    · exact storage_end.2.2
  have h := L.bound (i+1) (by omega)
  rw [L.step i hi] at h
  unfold base
  omega

theorem head_nat (hi : 2 ≤ i) (cap : L.cap i = 12250) (k : Fin 128) :
    (head (L.limit i) k).toNat = L.base i + 32*12250 + 4*k.val := by
  have room := L.limit_room hi cap
  unfold head limit
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,cap]
  omega

theorem head_link (hi : 2 ≤ i) (cap : L.cap i = 12250) (k : Fin 128) :
    LinkCell L.occupiedSpace (head (L.limit i) k) := by
  have room := L.limit_room hi cap
  left
  rw [alignToDword_toNat,L.head_nat hi cap]
  refine ⟨by omega,by omega,?_⟩
  rintro x ⟨r,j,hr,hj,e⟩
  unfold slot at e
  rcases lt_trichotomy r i with lt | rfl | gt
  · have sep := L.ordered hr lt
    omega
  · omega
  · have sep := L.ordered hi gt
    omega

theorem planted {l : Tree} {p : Place} {s : MachineState} {b : Bool}
    (hi : 2 ≤ i) (cap : L.cap i = 12250)
    (ptr : Append.pointer s ((Site.owner l).childFrame b + 8) = L.limit i)
    (zero : ∀ k, Append.pointer s (head (L.limit i) k) = 0) :
    Planted L.occupiedSpace l p s b [] (L.limit i) (fun _ => []) (head (L.limit i)) := by
  have room := L.limit_room hi cap
  refine ⟨ptr,⟨empty ?_ zero ?_ _,?_,by simp⟩,by simp [Forest],L.head_link hi cap⟩
  · intro k
    apply accessValid_of_nat <;> rw [L.head_nat hi cap] <;> (try unfold MEMORY_BYTES) <;> omega
  · intro k m eq
    have e := congrArg BitVec.toNat eq
    rw [L.head_nat hi cap,L.head_nat hi cap] at e
    exact Fin.ext (by omega)
  · intro k
    rw [L.head_nat hi cap]
    change 0x103ff8 + 8 ≤ _
    omega

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
