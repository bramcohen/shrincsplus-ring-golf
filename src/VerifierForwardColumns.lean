import VerifierForward2752

/-! Interpret the verifier's two conditional subtractions at each row.
The low bit of the unreduced child index selects the direction. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

/-- The route word is consumed least significant bit first. -/
def direction (route i : Nat) := route / 2^i % 2

/-- Position before processing row i, so row i stores column i+1. -/
def column (seed route : Nat) : Nat → Nat
  | 0 => seed
  | i+1 => (2 * column seed route i + direction route i) % 2049

def sibling (seed route i : Nat) :=
  (2 * column seed route i + (1 - direction route i)) % 2049

variable {seed route i : Nat} {s : MachineState}

theorem direction_lt (route i : Nat) : direction route i < 2 := Nat.mod_lt _ (by decide)

theorem column_lt (h : seed < 2049) (route i : Nat) : column seed route i < 2049 := by
  cases i with
  | zero => exact h
  | succ => exact Nat.mod_lt _ (by decide)

theorem sibling_lt (seed route i : Nat) : sibling seed route i < 2049 :=
  Nat.mod_lt _ (by decide)

/-- Both children are within the live row even before the width saturates. -/
theorem in_row {d : Nat} (h : seed < 2^d) (route i : Nat) :
    column seed route (i+1) < min (2^(d+i+1)) 2049 ∧
    sibling seed route i < min (2^(d+i+1)) 2049 := by
  have before (j : Nat) : column seed route j < 2^(d+j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      have := direction_lt route j
      rw [column, ← Nat.add_assoc, Nat.pow_succ]
      omega
  refine ⟨lt_min (before (i+1)) (Nat.mod_lt _ (by decide)), lt_min ?_ (sibling_lt _ _ _)⟩
  have := before i
  rw [sibling, Nat.pow_succ]
  omega

theorem children_ne (seed route i : Nat) :
    column seed route (i+1) ≠ sibling seed route i := by
  have := direction_lt route i
  rw [column, sibling]
  omega

theorem bits_nat (s : MachineState) (i : Nat) :
    (bits s i).toNat = (s.getMem 4360).toNat / 2^i := by
  induction i with
  | zero => simp [bits]
  | succ i ih =>
    rw [bits, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ih,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem bit_nat (s : MachineState) (i : Nat) :
    (bits s i &&& 1).toNat = direction (s.getMem 4360).toNat i := by
  rw [BitVec.toNat_and, bits_nat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem reduce_nat (x : Word) (h : x.toNat < 4098) :
    (reduce x).toNat = x.toNat % 2049 := by
  simp only [reduce, BitVec.ult, decide_eq_true_eq, show (2049#64).toNat = 2049 from rfl]
  split
  · omega
  · rw [BitVec.toNat_sub, show (2049#64).toNat = 2049 from rfl]; omega

private theorem next_nat (x : Word) (h : x.toNat < 2049) (s : MachineState) (i : Nat) :
    (next x (bits s i)).toNat = 2 * x.toNat + direction (s.getMem 4360).toNat i := by
  have := direction_lt (s.getMem 4360).toNat i
  rw [next, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bit_nat]
  omega

private theorem flip (x b : Nat) (hb : b < 2) :
    ((2*x+b) ^^^ 1) = 2*x + (1-b) := by
  have div : ((2*x+b) ^^^ 1) / 2 = x := by rw [Nat.xor_div_two]; simp; omega
  have bit : ((2*x+b) ^^^ 1) % 2 = 1 ↔ ¬ ((2*x+b) % 2 = 1 ↔ 1 % 2 = 1) :=
    Nat.xor_mod_two_eq_one
  omega

theorem own_nat (h : (s.getMem 4368).toNat < 2049) (i : Nat) :
    (ownIndex s i).toNat = column (s.getMem 4368).toNat (s.getMem 4360).toNat i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi := ih.trans_lt (column_lt h _ _)
    have d := direction_lt (s.getMem 4360).toNat i
    rw [ownIndex, reduce_nat _ (by rw [next_nat _ hi]; omega), next_nat _ hi, ih, column]

theorem sibling_nat (h : (s.getMem 4368).toNat < 2049) (i : Nat) :
    (reduce (next (ownIndex s i) (bits s i) ^^^ 1)).toNat =
      sibling (s.getMem 4368).toNat (s.getMem 4360).toNat i := by
  have hi := (own_nat h i).trans_lt (column_lt h _ _)
  have other : (next (ownIndex s i) (bits s i) ^^^ 1).toNat =
      2 * (ownIndex s i).toNat + (1 - direction (s.getMem 4360).toNat i) := by
    rw [BitVec.toNat_xor, next_nat _ hi]
    exact flip _ _ (direction_lt _ _)
  rw [reduce_nat _ (by rw [other]; omega), other, own_nat h, sibling]

end Alias29.U2752.Verifier.Forward
