import VerificationStages
import Alias29StartBase

/-! Convert the last leaf HASH answer to the two payload words for
the first path merge. The single-call layers have 120 low bits, the
doubled layers 119. As in Alias29TreeDouble, the other digit is the
third answer word modulo 131. -/

namespace Alias29.U2752.LeafAnswer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open VerifyPlan (candidate)
set_option autoImplicit false

abbrev Node := BitVec 129
abbrev Answer := BitVec 256

def width (i : Fin 4) : Nat := if candidate.doubled i then 119 else 120

def residue (a : Answer) := (a.extractLsb' 128 64).toNat % 131

def value (i : Fin 4) (a : Answer) :=
  (a.extractLsb' 0 (width i)).toNat + residue a * 2^width i

def node (i : Fin 4) (a : Answer) : Node := .ofNat 129 (value i a)

def high (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

theorem widths : [width 0, width 1, width 2, width 3] = [120,119,119,120] ∧
    ∀ i, width i = 119 ∨ width i = 120 := by decide +kernel

theorem bound (i : Fin 4) (a : Answer) :
    value i a < 131 * 2^width i ∧ 131 * 2^width i < 2^128 := by
  have q : residue a < 131 := Nat.mod_lt _ (by decide)
  have low := (a.extractLsb' 0 (width i)).isLt
  unfold value
  rcases widths.2 i with h|h <;> rw [h] at low ⊢ <;> omega

theorem node_nat (i : Fin 4) (a : Answer) : (node i a).toNat = value i a := by
  obtain ⟨lt, small⟩ := bound i a
  rw [node, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem high_zero (i : Fin 4) (a : Answer) : high (node i a) = 0 := by
  have small := (bound i a).1.trans (bound i a).2
  rw [high, BitVec.getLsbD, node_nat, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt small]
  rfl

theorem split (i : Fin 4) (a : Answer) :
    (node i a).toNat % 2^width i = a.toNat % 2^width i ∧
    (node i a).toNat / 2^width i = residue a := by
  rw [node_nat, value, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (a.extractLsb' 0 (width i)).isLt,
    zero_add, Nat.mod_eq_of_lt (a.extractLsb' 0 (width i)).isLt,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact ⟨rfl, rfl⟩

/-- Read the layer mask, giving the number of top bits to clear. -/
def gap (r : Word) : Word := ((6#64 >>> (r.toNat % 64)) &&& 1#64) + 8#64

theorem shifts : ∀ i : Fin 4,
    let g := gap (.ofNat 64 i.val)
    g.toNat % 64 = 128 - width i ∧ (0#64 - g).toNat % 64 = width i - 64 := by
  decide +kernel

def upper (g m q : Word) :=
  ((m <<< (g.toNat % 64)) >>> (g.toNat % 64)) |||
    (rv64_remu q 131#64 <<< ((0#64 - g).toNat % 64))

theorem parts (i : Fin 4) (a : Answer) :
    (node i a).extractLsb' 0 64 = a.extractLsb' 0 64 ∧
    (node i a).extractLsb' 64 64 = upper (gap (.ofNat 64 i.val))
      (a.extractLsb' 64 64) (a.extractLsb' 128 64) := by
  have q : (rv64_remu (a.extractLsb' 128 64) 131#64).toNat = residue a :=
    rv64_remu_toNat _ _ (by decide)
  have fits : residue a < 131 := Nat.mod_lt _ (by decide)
  obtain ⟨left, right⟩ := shifts i
  have w : 64 - (128 - width i) = width i - 64 := by have := widths.2 i; omega
  have small : residue a * 2^(width i - 64) < 2^64 := by
    rcases widths.2 i with h|h <;> rw [h] <;> omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, node_nat, value, Nat.shiftRight_zero]
    rcases widths.2 i with h|h <;> rw [h] <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [upper, left, right, BitVec.toNat_or, bv_shl_shr_toNat _ _ (by omega), w,
      BitVec.toNat_shiftLeft, q, Nat.shiftLeft_eq, Nat.mod_eq_of_lt small,
      ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by positivity))]
    simp only [BitVec.extractLsb'_toNat, node_nat, value, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    rcases widths.2 i with h|h <;> rw [h] <;> omega

/-- Positions on a shallow row skip half the deep leaves. -/
def index (i : Fin 4) (p : Nat) : Nat :=
  let d := Cycles.deep i.val
  if 2*d ≤ p then d + (p - 2*d) else p

theorem parity (i : Fin 4) (p : Nat) : index i p % 2 = p % 2 := by
  have even : ∀ j : Fin 4, Cycles.deep j.val % 2 = 0 := by decide +kernel
  have := even i
  unfold index
  dsimp only
  split <;> omega

#print axioms widths
#print axioms bound
#print axioms high_zero
#print axioms split
#print axioms shifts
#print axioms parts
#print axioms parity
end Alias29.U2752.LeafAnswer

-- rss41002
