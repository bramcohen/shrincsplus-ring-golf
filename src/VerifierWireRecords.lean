import VerifierWireDividend
import VerifierExtractStore
import VerifierTopWords

/-! Interpret fixed-field output records. All 143 records, including
the zero-width nonces, use the descriptor product as high stride.
Lengths and the range of the third limb hold for arbitrary bytes. -/
namespace Alias29.U2752.Verifier.FixedWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot fixedWidth)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

def value (b : Bytes 2752) (i : Nat) :=
  Extract.decoded b ((fixed (i+1)).getD 0 0) ((fixed (i+1)).getD 1 0)
    (fixedWidth i) (stride i)

/-- The three little-endian limbs and the unused modulus word. -/
structure Record (s : MachineState) (p : Word) (v : Nat) : Prop where
  field : Combine.record s p = v
  modulus : s.getMem (p+24) = 0

/-- A fixed loop stores field i+1 in slot i. The salt has no slot. -/
def Outputs (s : MachineState) (b : Bytes 2752) :=
  ∀ i : Fin 143, Combine.record s (slot 0x2000 i.val) = value b i.val ∧
    s.getMem (slot 0x2000 i.val + 24) = 0

variable {s t : MachineState} {p : Word} {v : Nat} {k : Fin 4} {b : Bytes 2752}

theorem Record.words (a : Record s p v) :
    (s.getMem p).toNat = v % 2^64 ∧
    (s.getMem (p+8)).toNat = v / 2^64 % 2^64 ∧
    (s.getMem (p+16)).toNat = v / 2^128 :=
  Combine.readback a.field

theorem Record.one (a : Record s p v) (fit : v < 2^64) :
    (s.getMem p).toNat = v ∧ s.getMem (p+8) = 0 ∧ s.getMem (p+16) = 0 := by
  obtain ⟨lo, mid, hi⟩ := a.words
  refine ⟨lo.trans (Nat.mod_eq_of_lt fit), ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [mid, Nat.div_eq_of_lt fit]
    rfl
  · apply BitVec.eq_of_toNat_eq
    rw [hi, Nat.div_eq_of_lt (by omega : v < 2^128)]
    rfl

theorem Record.two (a : Record s p v) (fit : v < 2^128) :
    Last.wide (s.getMem p) (s.getMem (p+8)) = v ∧ s.getMem (p+16) = 0 := by
  have hi : s.getMem (p+16) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [a.words.2.2, Nat.div_eq_of_lt fit]
    rfl
  have eq := a.field
  rw [Combine.record, Combine.limbs, hi, show (0 : Word).toNat = 0 from rfl, Nat.zero_mul,
    Nat.add_zero, Nat.mul_comm _ (2^64)] at eq
  exact ⟨eq, hi⟩

theorem Outputs.keep (a : Outputs s b)
    (same : ∀ p : Word, 0x2000 ≤ p.toNat → p.toNat < 0x31e0 → t.getMem p = s.getMem p) :
    Outputs t b := by
  rintro ⟨j,hj⟩
  have addr : (slot 0x2000 j).toNat = 0x2000 + 32*j := bv_ofNat_toNat_of_lt (by omega)
  have eq (off : Word) (small : off.toNat ≤ 24) :
      t.getMem (slot 0x2000 j + off) = s.getMem (slot 0x2000 j + off) := by
    apply same <;> rw [BitVec.toNat_add, addr, Nat.mod_eq_of_lt (by omega)] <;> omega
  rw [Combine.record, same _ (by rw [addr]; omega) (by rw [addr]; omega),
    eq 8 (by decide), eq 16 (by decide), eq 24 (by decide)]
  exact a ⟨j,hj⟩

theorem value_bound (b : Bytes 2752) (j : Fin 143) :
    value b j.val < 2^(fixedWidth j.val) * (fixed (j.val+1)).getD 0 0 := by
  have pos := (Wire.fixed_radix_bounds j).1
  let w := 2^(fixedWidth j.val)
  let q := dividend b j.val % (fixed (j.val+1)).getD 0 0
  have rem : q + 1 ≤ (fixed (j.val+1)).getD 0 0 := Nat.mod_lt _ pos
  have step : w*q + w ≤ w * (fixed (j.val+1)).getD 0 0 := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left w rem
  unfold value Extract.decoded Wire.descRead
  rw [Nat.add_comm]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos _)) _) step

theorem Outputs.high_bit (a : Outputs s b) (j : Fin 143) :
    (s.getMem (slot 0x2000 j.val + 16)).toNat ≤ 1 := by
  have cap : ∀ i : Fin 143, 2^(fixedWidth i.val) * (fixed (i.val+1)).getD 0 0 ≤ 2^129 :=
    by decide +kernel
  have h : Record s (slot 0x2000 j.val) (value b j.val) := ⟨(a j).1, (a j).2⟩
  rw [h.words.2.2]
  have := (value_bound b j).trans_le (cap j)
  omega

/-- Even a malformed high strip leaves a valid quarter nonce in
the field that the ring loads at 0x3120. -/
theorem Outputs.ring_bound (a : Outputs s b) : (s.getMem 0x3120).toNat < 5 := by
  have cap : value b 137 < 5 := value_bound b 137
  have r : Record s 0x3120 (value b 137) := ⟨(a 137).1, (a 137).2⟩
  rw [(r.one (by omega)).1]
  exact cap

/-- The incoming two words of the final sibling reconstruction
always fit the wire type, independent of the residual check. -/
theorem Outputs.quotient (a : Outputs s b) :
    ∃ q : Last.Field139, Last.wide (s.getMem 12608) (s.getMem 12616) = q.val := by
  have cap : value b 138 < 2^62 * 190214365 := value_bound b 138
  have r : Record s 0x3140 (value b 138) := ⟨(a 138).1, (a 138).2⟩
  exact ⟨⟨_,cap⟩, (r.two (by omega)).1⟩

theorem packed_value (sig : Wire.Sig2752 k) (j : Fin 143) :
    value (Wire.pack sig) j.val = (Wire.fields sig).getD (j.val+1) 0 := by
  rw [value, stride_layout k _ j.isLt.le]
  exact Wire.image_read_fixed k sig j

theorem Outputs.packed {sig : Wire.Sig2752 k} (a : Outputs s (Wire.pack sig))
    (j : Nat) (hj : j < 143) :
    Record s (slot 0x2000 j) ((Wire.fields sig).getD (j+1) 0) :=
  ⟨(a ⟨j,hj⟩).1.trans (packed_value sig ⟨j,hj⟩), (a ⟨j,hj⟩).2⟩

end Alias29.U2752.Verifier.FixedWire
