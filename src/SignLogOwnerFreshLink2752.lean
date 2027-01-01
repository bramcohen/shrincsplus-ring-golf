import SignLogOwnerBucketRead2752

/-! Derive freshness of the pending link from the frame count.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain Pending pointer)
open Heap (Bounds headPtr beginAt endAt limitAt)
open Lazy (record)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s : MachineState} {h : Height} {n j : Nat} {a q p : Word} {xs : List Word}

theorem chain_end (c : Chain s a xs q) :
    q = a ∨ ∃ x ∈ xs, q = x+28 := by
  induction c with
  | nil => exact .inl rfl
  | @cons a x d ys _ _ _ _ ih =>
    right
    rcases ih with e|⟨y,hy,e⟩
    · exact ⟨x,by simp,e⟩
    · exact ⟨y,by simp [hy],e⟩

theorem link_fresh (b : Bounds h s j n) (room : endAt s j < limitAt s j)
    (k : Fin 128) (c : Chain s (cells (headPtr s j) k) xs q)
    (used : ∀ x ∈ xs, ∃ i, i < n ∧ x = record s j i) :
    q ≠ record s j n + 28 := by
  have bound := b.high
  have space := b.room room
  have addr : (record s j n).toNat = endAt s j :=
    ((b.records le_rfl).addr le_rfl).trans b.count
  have off : (28 : Word).toNat = 28 := rfl
  have fresh : (record s j n + 28).toNat = endAt s j + 28 := by
    rw [BitVec.toNat_add_of_lt (by omega),addr,off]
  intro eq
  rw [← eq] at fresh
  rcases chain_end c with rfl|⟨x,hx,e⟩
  · change (headPtr s j).toNat ≤ 0x800000 at bound
    change endAt s j + 32 ≤ (headPtr s j).toNat at space
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at fresh
    omega
  · obtain ⟨i,lt,rfl⟩ := used x hx
    have old := (b.records le_rfl).addr lt.le
    have count := b.count
    unfold beginAt at count
    rw [e,BitVec.toNat_add_of_lt (by omega),off] at fresh
    omega

theorem pending_link (e : Entry p) (apart : q ≠ p+28) (zero : pointer s (p+28) = 0) :
    Pending s q p := by
  obtain ⟨lo,hi,align⟩ := e
  have eight : (8 : Word).toNat = 8 := rfl
  have off : (28 : Word).toNat = 28 := rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_,apart,zero⟩
  · intro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [BitVec.toNat_add_of_lt (by omega)] <;>
      (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [BitVec.toNat_add_of_lt (by omega)] <;>
      (try unfold MEMORY_BYTES) <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem next_entry (b : Bounds h s j n) (room : endAt s j < limitAt s j) :
    Entry (record s j n) := by
  have space := (b.room room).trans b.high
  have addr : (record s j n).toNat = endAt s j :=
    ((b.records le_rfl).addr le_rfl).trans b.count
  have low := b.low
  have count := b.count
  have align := b.align
  unfold Entry
  rw [addr]
  exact ⟨by omega,space,by omega⟩

#print axioms next_entry
#print axioms chain_end
#print axioms link_fresh
#print axioms pending_link
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
