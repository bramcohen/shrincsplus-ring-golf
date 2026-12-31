import VerifierWireDividend
import VerifierExtractStore
import VerifierTopWords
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
structure Record (s : MachineState) (p : Word) (v : Nat) : Prop where
 field : Combine.record s p = v
 modulus : s.getMem (p+24) = 0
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
theorem packed_value (sig : Wire.Sig2752 k) (j : Fin 143) :
  value (Wire.pack sig) j.val = (Wire.fields sig).getD (j.val+1) 0 := by
 rw [value, stride_layout k _ j.isLt.le]
 exact Wire.image_read_fixed k sig j
theorem Outputs.packed {sig : Wire.Sig2752 k} (a : Outputs s (Wire.pack sig))
  (j : Nat) (hj : j < 143) :
  Record s (slot 0x2000 j) ((Wire.fields sig).getD (j+1) 0) :=
 ⟨(a ⟨j,hj⟩).1.trans (packed_value sig ⟨j,hj⟩), (a ⟨j,hj⟩).2⟩
#print axioms Record.words
#print axioms Record.one
#print axioms Record.two
#print axioms Outputs.keep
#print axioms packed_value
#print axioms Outputs.packed
end Alias29.U2752.Verifier.FixedWire
