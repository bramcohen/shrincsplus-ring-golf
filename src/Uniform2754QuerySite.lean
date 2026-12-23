import Uniform2754PackHdrWire

/-! UNTESTED. One canonical masked site of a query: the low 40 bits of its word 0. The machine test, word 0 AND the
40-bit mask, computes exactly this number. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. The masked site of a query: the low 40 bits of word 0. -/
def querySite (q : Query) : Nat := (unpackWord q.2 0).toNat % 2 ^ 40

/-- UNTESTED. Masking word 0 with the 40-bit mask gives the masked site. -/
theorem and_mask_querySite (q : Query) :
    (unpackWord q.2 0 &&& BitVec.ofNat 64 (2 ^ 40 - 1)).toNat = querySite q := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have e : (2 ^ 40 - 1) % 2 ^ 64 = 2 ^ 40 - 1 := by decide
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- UNTESTED. The masked site of a circuit query does not depend on its nodes. -/
theorem querySite_wireCircuit (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes nodes2 : List Node) :
    querySite (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes) =
      querySite (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes2) :=
  wireCircuit_site40 blocks hb kind layer word1 idx1 idx2 step nodes nodes2

#print axioms and_mask_querySite
#print axioms querySite_wireCircuit
end Alias29.Images.FieldTree
