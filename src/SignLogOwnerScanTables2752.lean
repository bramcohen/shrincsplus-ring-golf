import SignLogOwnerFirstScan2752

/-! A scan preserves every live bucket, including the opposite table.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append (Chain pointer)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
open Heap (headPtr Bounds)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t u v : MachineState} {h : Height} {j n : Nat} {a q : Word}
  {xs : List Word} {items : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem OffCursor.read (f : OffCursor s u) (high : 0x104000 ≤ a.toNat) :
    pointer u a = pointer s a := by
  have ne : alignToDword a ≠ 0x101058 := by
    intro eq
    have loc := alignToDword_toNat a
    rw [eq,show (0x101058 : Word).toNat = 0x101058 from rfl] at loc
    omega
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,f _ ne]

theorem OffCursor.chain (f : OffCursor s u) (c : Chain s a xs q)
    (high : 0x104000 ≤ a.toNat) (used : ∀ x ∈ xs, Entry x) : Chain u a xs q := by
  induction c with
  | nil valid zero => exact .nil valid ((f.read high).trans zero)
  | @cons a x d ys valid read node tail ih =>
    exact .cons valid ((f.read high).trans read) node
      (ih (record_link (used x (by simp))).1 (fun y hy => used y (by simp [hy])))

theorem OffCursor.field (f : OffCursor s u) (hi : j < 128) (off : Nat)
    (use : off = 8 ∨ off = 12) :
    TopSeek.word u (framePtr j) off = TopSeek.word s (framePtr j) off := by
  have ne : framePtr j + 8 ≠ 0x101058 := by
    intro eq
    have loc := Lazy.frame_nat hi
    have a : (8 : Word).toNat = 8 := rfl
    have z : (0x101058 : Word).toNat = 0x101058 := rfl
    rw [← eq,BitVec.toNat_add_of_lt (by omega)] at z
    omega
  have align : alignToDword (BitVec.ofNat 64 off) = 8 := by rcases use with rfl|rfl <;> rfl
  rw [TopSeek.word,TopSeek.word,align,f _ ne]

theorem Buckets.off (b : Buckets s t (cells (headPtr s j)) items ends)
    (l : OffCursor s u) (r : OffCursor t v) (bound : Bounds h s j n) (hi : j < 128)
    (live : ∀ i, ∀ x ∈ items i, Entry x) :
    Buckets u v (cells (headPtr u j)) items ends := by
  have same : headPtr u j = headPtr s j := l.field hi 8 (.inl rfl)
  have high (i : Fin 128) : 0x104000 ≤ (cells (headPtr s j) i).toNat := by
    obtain ⟨lo,top,_⟩ := bound.head_range
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [same]
  exact ⟨fun i => l.chain (b.left i) (high i) (live i),
    fun i => r.chain (b.right i) (high i) (live i),b.apart⟩

#print axioms OffCursor.read
#print axioms OffCursor.chain
#print axioms OffCursor.field
#print axioms Buckets.off
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
