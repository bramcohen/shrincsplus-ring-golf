import Alias29PkArithmetic
import KeyExitWords
import Uniform2752DigestLayout

/-! Reconstruct the final HT3 sibling from wire field 139, the digest
token, the public-key residue and the current node's low 19 bits. -/
namespace Alias29.U2752.Verifier.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
open Uniform2752.Digest (Token)
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Field139 := Fin (2^62 * 190214365)

def digit (x : Node) (pk : PublicKey) : ℕ :=
  (pk.toNat % 5 + 5 - x.toNat / 2^19 % 5) % 5

def upper (q : Field139) (m : Token) (x : Node) (pk : PublicKey) : ℕ :=
  (q.val * 75723 + m.val) * 5 + digit x pk

def candidate (q : Field139) (m : Token) (x : Node) (pk : PublicKey) : ℕ :=
  upper q m x pk * 2^19 + x.toNat % 2^19

/-- Even the padded last quotient cannot wrap during the shift. -/
theorem upper_lt (q : Field139) (m : Token) (x : Node) (pk : PublicKey) :
    upper q m x pk < 2^109 := by
  have := q.isLt
  have := m.isLt
  unfold upper digit
  omega

/-- Inverse of the split for two matched children. Only the residue
of the packed key matters. -/
theorem recover (q : Field139) (m : Token) (x y : Node) (pk : PublicKey)
    (field : q.val = y.toNat / 2^19 / (5 * 75723))
    (mark : m.val = y.toNat / 2^19 / 5 % 75723)
    (label : x.toNat % 2^19 = y.toNat % 2^19)
    (sum : pk.toNat % 5 = pkSumOf x y) :
    candidate q m x pk = y.toNat := by
  have d : digit x pk = y.toNat / 2^19 % 5 := by
    rw [digit, sum]
    change (((x.toNat / 2^19 + y.toNat / 2^19) % 5 + 5 - x.toNat / 2^19 % 5) % 5) = _
    rw [Nat.add_mod (x.toNat / 2^19) (y.toNat / 2^19)]
    omega
  rw [candidate, upper, label, d, field, mark, ← Nat.div_div_eq_div_mul]
  omega

/-- A single wire quotient and token straddle the cutoff. The last
valid node and its successor require different key residues. -/
theorem cutoff :
    let q : Field139 := ⟨877208925319377476307426382, by decide⟩
    let m : Token := ⟨37516, by decide⟩
    candidate q m 524287 1 = 131 * 2^120 - 1 ∧
    candidate q m 0 2 = 131 * 2^120 := by decide +kernel

def wide (a b : Word) : ℕ := a.toNat + 2^64 * b.toNat

/-- The two applications of MULHU, MUL, MUL, ADD, ADD, SLTU, ADD
use the low product as the SLTU comparison operand. -/
theorem expand_eq (a b d n : Word) (fit : wide a b * n.toNat + d.toNat < 2^128) :
    wide (a*n + d) (b*n + rv64_mulhu a n +
      if (a*n + d).ult (a*n) then 1 else 0) = wide a b * n.toNat + d.toNat := by
  have prod : (a*n).toNat + 2^64 * (rv64_mulhu a n).toNat = a.toNat * n.toNat := by
    rw [BitVec.toNat_mul, rv64_mulhu_toNat, Nat.mod_add_div]
  have sum := (carry_eq d (a*n)).1
  rw [carry, BitVec.add_comm d] at sum
  unfold wide at fit ⊢
  rw [Nat.add_mul, Nat.mul_assoc] at fit ⊢
  rw [BitVec.toNat_add (b*n + _), BitVec.toNat_add (b*n), BitVec.toNat_mul]
  omega

private theorem key_mod (pk : PublicKey) :
    ((KeyExit.lo pk).toNat % 5 + (KeyExit.hi pk).toNat % 5) % 5 = pk.toNat % 5 := by
  have e := Nat.mod_add_div pk.toNat (2^64)
  rw [KeyExit.lo, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one,
    show (KeyExit.hi pk).toNat = pk.toNat / 2^64 from limb1 pk]
  conv_rhs => rw [← e, Nat.add_mod, Nat.mul_mod, show 2^64 % 5 = 1 by decide, one_mul]
  rw [Nat.mod_mod]

private theorem current_mod (x : Node) :
    (rem5 ((nodeLo0 x >>> 19) + (rem5 (nodeLo1 x) <<< 1))).toNat = x.toNat / 2^19 % 5 := by
  rw [← nodeResidue_eq, nodeResidue, rem5_nat, BitVec.toNat_add,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, rem5_nat, limb1, nodeLo0, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (a := _ % 5 * 2^1) (by omega), Nat.mod_eq_of_lt (a := _ + _) (by omega),
    pow_one, Nat.mul_comm _ 2]

/-- The legacy shifts bracketing the two blocks cancel on the digit. -/
theorem restore_eq (x : Node) (pk : PublicKey) :
    ((rem5 (rem5 (KeyExit.lo pk) + rem5 (KeyExit.hi pk) + 5#64 -
      rem5 ((nodeLo0 x >>> 19) + (rem5 (nodeLo1 x) <<< 1))) <<< 19) >>> 19).toNat =
      digit x pk := by
  have safe : rem5 ((nodeLo0 x >>> 19) + (rem5 (nodeLo1 x) <<< 1)) ≤
      rem5 (KeyExit.lo pk) + rem5 (KeyExit.hi pk) + 5#64 := by
    rw [BitVec.le_def, current_mod, BitVec.toNat_add, BitVec.toNat_add, rem5_nat, rem5_nat,
      show (5#64).toNat = 5 by rfl]
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, rem5_nat, BitVec.toNat_sub_of_le safe, current_mod,
    BitVec.toNat_add, BitVec.toNat_add, rem5_nat, rem5_nat, show (5#64).toNat = 5 by rfl,
    digit, ← key_mod]
  omega

def shifted (a b : Word) : Word := (b <<< 19) ||| (a >>> 45)
def insert (a : Word) (x : Node) : Word := (a <<< 19) ||| ((nodeLo0 x <<< 45) >>> 45)

private theorem join (a b : Word) (small : b.toNat < 2^19) :
    ((a <<< 19) ||| b).toNat = a.toNat % 2^45 * 2^19 + b.toNat := by
  have e : (a <<< 19).toNat = (a.toNat % 2^45) <<< 19 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact Nat.mul_mod_mul_right (2^19) a.toNat (2^45)
  rw [BitVec.toNat_or, e, ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]

theorem shifted_eq (a b : Word) (fit : wide a b < 2^109) :
    (shifted a b).toNat = wide a b / 2^45 := by
  have := a.isLt
  unfold wide at fit ⊢
  rw [shifted, join, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

theorem inserted_eq (a b : Word) (x : Node) (fit : wide a b < 2^109) :
    wide (insert a x) (shifted a b) = wide a b * 2^19 + x.toNat % 2^19 := by
  have low : ((nodeLo0 x <<< 45) >>> 45).toNat = x.toNat % 2^19 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [wide, shifted_eq a b fit, insert, join _ _ (by rw [low]; omega), low, wide]
  omega

theorem limbs (a b : Word) (n : ℕ) (val : wide a b = n) :
    a = nodeLo0 (BitVec.ofNat 128 n) ∧ b = nodeLo1 (BitVec.ofNat 128 n) := by
  have := a.isLt
  have := b.isLt
  unfold wide at val
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  · rw [limb1, BitVec.toNat_ofNat]
    omega

end Alias29.U2752.Verifier.Last
