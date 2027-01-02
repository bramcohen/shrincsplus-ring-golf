import VerifierDescriptorDispatch

/-! Descriptor addresses and field limits for the two expand loops.
The low-strip test uses bit offsets, including the five width-zero
nonce fields. The descriptor itself always occupies four words. -/
namespace Alias29.U2752.Verifier.Descriptors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

/-- Byte bounds of a descriptor in the two contiguous tables. -/
structure InTable (p : Word) : Prop where
  lo : descriptors ≤ p.toNat
  hi : p.toNat + 32 ≤ paths + 4*1152
  aligned : p.toNat % 8 = 0

private theorem location {a i : Nat} (lo : descriptors ≤ a) (align : a%8 = 0)
    (hi : a + 32*i + 32 ≤ paths + 4*1152) : InTable (slot a i) := by
  have addr : (slot a i).toNat = a + 32*i := by
    rw [slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold paths descriptors base at hi; omega)]
  constructor <;> rw [addr] <;> omega

theorem fixed_location (i : Fin 143) : InTable (slot descriptors i.val) :=
  location le_rfl (by decide) (by unfold paths; omega)

theorem path_location (k : Fin 4) (j : Fin 36) : InTable (slot (pathBase k) j.val) := by
  apply location
  · unfold pathBase paths; omega
  · unfold pathBase paths descriptors base; omega
  · unfold pathBase; omega

variable {p : Word}

theorem InTable.word (b : InTable p) (off : Word) (hi : off.toNat ≤ 24) :
    descriptors ≤ (p+off).toNat ∧ (p+off).toNat < paths + 4*1152 := by
  obtain ⟨lo, room, _⟩ := b
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold paths descriptors base at room; omega)]
  omega

theorem InTable.valid (b : InTable p) (off : Word) (hi : off.toNat ≤ 24)
    (align : off.toNat % 8 = 0) : accessValid (p+off) 8 = true := by
  obtain ⟨_, room, al⟩ := b
  unfold paths descriptors base at room
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : p.toNat + off.toNat < 2^64)]
  constructor <;> omega

theorem InTable.loads (b : InTable p) :
    accessValid p 8 = true ∧ accessValid (p+8) 8 = true ∧
    accessValid (p+16) 8 = true ∧ accessValid (p+24) 8 = true :=
  ⟨by have v := b.valid 0 (by decide) (by decide); rw [add_zero] at v; exact v,
    b.valid 8 (by decide) (by decide), b.valid 16 (by decide) (by decide),
    b.valid 24 (by decide) (by decide)⟩

abbrev Fits (r pos n : Nat) := 0 < r ∧ r ≤ 2^28 ∧ Combine.Width n ∧ pos+n ≤ 8*2549

theorem fixed_bounds : ∀ i : Fin 143,
    Fits ((fixed (i.val+1)).getD 0 0) ((fixed (i.val+1)).getD 1 0)
      (Combine.fixedWidth i.val) ∧ (fixed (i.val+1)).getD 3 0 = 0 := by
  decide +kernel

theorem path_bounds : ∀ k : Fin 4, ∀ j : Fin 36,
    let xs := pathRow k.val
    Fits (xs.getD (4*j.val) 0) (xs.getD (4*j.val+1) 0) (Combine.pathWidth k.val j.val) ∧
    1 ≤ xs.getD (4*j.val+3) 0 ∧ xs.getD (4*j.val+3) 0 ≤ 512 := by
  decide +kernel

end Alias29.U2752.Verifier.Descriptors
