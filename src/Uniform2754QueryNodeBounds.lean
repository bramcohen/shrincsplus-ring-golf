import Uniform2754QueryNodeAt

/-! UNTESTED. Outside the 24-bit mask the node reader cannot match a node whose top bit is set, and on a circuit
query whose node list ends before position `i` the mask bit there is clear; so a set-top-bit node never matches
past the claimed nodes. Positions are bounded by the mask width, no padding words are read as nodes. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. At positions 24 and above the mask bit of any query is clear. -/
theorem maskBit_high (q : Query) {i : Nat} (hi : 24 ≤ i) :
    (((unpackWord q.2 0).toNat >>> 40) / 2 ^ i) % 2 = 0 := by
  have hw := (unpackWord q.2 0).isLt
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have : (unpackWord q.2 0).toNat / 2 ^ (40 + i) = 0 := by
    apply Nat.div_eq_of_lt
    calc (unpackWord q.2 0).toNat < 2 ^ 64 := hw
      _ ≤ 2 ^ (40 + i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [this]

/-- UNTESTED. At positions 24 and above the reader rejects every node with its top bit set. -/
theorem nodeAt_high_false (q : Query) {i : Nat} (hi : 24 ≤ i) (y : Node) (hy : nodeHiBit y = 1) :
    nodeAt q i y = false := by
  simp only [nodeAt, maskBit_high q hi, hy]
  simp

#print axioms maskBit_high
#print axioms nodeAt_high_false
end Alias29.Images.FieldTree
