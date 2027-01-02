import VerifierPathDivide
import VerifierDescriptors2752
import VerifierExtractStore

/-! The running quotient at the second unpack loop. A slot is numbered
from zero within the selected row. Slot i reads wire field 144+i. -/
namespace Alias29.U2752.Verifier.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 25000

def radix (k : Fin 4) (i : Nat) := (pathRow k.val).getD (4*i) 0
def offset (i : Nat) := 16648 + 104*i
def stride (k : Fin 4) (i : Nat) := Wire.highStart (Wire.layout k) (144+i)
def high (k : Fin 4) (sig : Bytes 2752) (i : Nat) :=
  sig.toNat / 256^2549 / stride k i

def decoded (k : Fin 4) (sig : Bytes 2752) (i : Nat) :=
  Extract.decoded sig (radix k i) (offset i) 104 (stride k i)

theorem position : ∀ k : Fin 4, ∀ i : Fin 36,
    (pathRow k.val).getD (4*i.val+1) 0 = offset i.val := by decide +kernel

theorem decoded_pack (k : Fin 4) (sig : Wire.Sig2752 k) (i : Fin 36) :
    decoded k (Wire.pack sig) i.val = (Wire.fields sig).getD (144+i.val) 0 := by
  have h := Wire.image_read_path k sig i
  rw [position, show (pathRow k.val).getD (4*i.val+2) 0 = 104 from Combine.path_width k i] at h
  exact h

theorem stride_step (k : Fin 4) (i : Fin 36) :
    stride k (i.val+1) = stride k i.val * radix k i.val := by
  have bound : 144+i.val < (Wire.layout k).length := by rw [Wire.layout_length]; omega
  unfold stride Wire.highStart radix
  rw [← Nat.add_assoc, List.take_succ_eq_append_getElem bound, List.map_append,
    List.prod_append, (Wire.desc_path k i).1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound]
  simp

theorem high_step (k : Fin 4) (sig : Bytes 2752) (i : Fin 36) :
    high k sig i.val / radix k i.val = high k sig (i.val+1) := by
  rw [high, high, stride_step, Nat.div_div_eq_div_mul]

theorem high_end (k : Fin 4) (sig : Bytes 2752) :
    high k sig 36 = sig.toNat / (256^2549 * highProduct k) := by
  have prod : stride k 36 = highProduct k := by
    unfold stride Wire.highStart
    rw [List.take_of_length_le (by rw [Wire.layout_length])]
    exact (Wire.layout_radices k).2
  rw [high, prod, Nat.div_div_eq_div_mul]

theorem canonical (k : Fin 4) (sig : Bytes 2752) :
    high k sig 36 = 0 ↔ Wire.unpack k sig ≠ none := by
  have positive : 0 < highProduct k := lt_trans (by decide : 0 < 256^202) (capacity.2 k).1
  rw [high_end, Nat.div_eq_zero_iff_lt (Nat.mul_pos (by decide) positive), ne_eq,
    Wire.unpack_eq_none_iff, not_le]

/-- The final test sees a quotient of zero on every packed input. -/
theorem high_pack (k : Fin 4) (sig : Wire.Sig2752 k) : high k (Wire.pack sig) 36 = 0 := by
  rw [canonical, Wire.unpack_pack]
  exact Option.some_ne_none _

/-- The index counts the 32-bit limbs below the top active one.
Each iteration drops at most one limb even if the quotient is zero. -/
def index (k : Fin 4) (sig : Bytes 2752) (m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => nextIndex (index k sig m i) (high k sig (i+1))

def tail (i : Nat) := Extract.tailCost (offset i) 104

def bill (fee : Nat → Nat → Nat) (k : Fin 4) (sig : Bytes 2752) (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bill fee k sig m i + (fee (index k sig m i) (high k sig (i+1)) + tail i)

abbrev steps := bill instructions
abbrev cost := bill cycles

theorem index_le (k : Fin 4) (sig : Bytes 2752) (m i : Nat) : index k sig m i ≤ m := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [index, nextIndex, lastIndex]
    split <;> omega

theorem cost_le (k : Fin 4) (sig : Bytes 2752) (m i : Nat) :
    cost k sig m i ≤ i * (8 + 15*(m+1)) + ((List.range i).map tail).sum := by
  induction i with
  | zero => simp [cost, bill]
  | succ i ih =>
    have fee : cycles (index k sig m i) (high k sig (i+1)) ≤ 8 + 15*(m+1) := by
      have bound := index_le k sig m i
      unfold cycles trimCost
      split_ifs <;> omega
    rw [cost, bill, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Nat.succ_mul]
    unfold cost at ih
    omega

theorem total (k : Fin 4) (sig : Bytes 2752) (m : Nat) (hm : m ≤ 50) :
    cost k sig m 36 ≤ 29084 := by
  have t := cost_le k sig m 36
  rw [show ((List.range 36).map tail).sum = 1256 by decide +kernel] at t
  omega

end Alias29.U2752.Verifier.PathLoop
