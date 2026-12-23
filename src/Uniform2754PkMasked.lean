import Uniform2754PackHdrLeafKind
import Alias29PkCore

/-! UNTESTED. The public-key merge and repeat headers have bit 31 set in their low 40 bits, while every circuit or
replay header with second index below 8 has bit 31 clear; so their masked headers never coincide, for any masks,
nodes and answers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images

/-- UNTESTED. Word 0 of the merge query. -/
theorem pkMerge_word0 (p : Startup.Node × Startup.Node) : (unpackWord (Pk.merge p).2 0).toNat = 2147496448 := by
  simp only [Pk.merge, query_word 1 (by decide) _ (j := 0) (by decide)]
  rfl

/-- UNTESTED. Word 0 of the repeat query. -/
theorem pkRepeat_word0 (j : Nat) (a : BitVec 256) :
    (unpackWord (Pk.repeatQ j a).2 0).toNat = (0x80003a00 + 2 ^ 33 * j) % 2 ^ 64 := by
  simp only [Pk.repeatQ, query_word 1 (by decide) _ (j := 0) (by decide), Pk.header, BitVec.toNat_ofNat]

/-- UNTESTED. A circuit header with second index below 8 differs from the merge header in its low 40 bits. -/
theorem wireCircuit_low40_ne_merge (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (h2 : idx2 < 8) (p : Startup.Node × Startup.Node) :
    (unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 0).toNat % 2 ^ 40 ≠
      (unpackWord (Pk.merge p).2 0).toNat % 2 ^ 40 := by
  rw [wireCircuit_word0, packHdr0_low40, pkMerge_word0]
  omega

/-- UNTESTED. A circuit header with second index below 8 differs from every repeat header in its low 40 bits. -/
theorem wireCircuit_low40_ne_repeat (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (h2 : idx2 < 8) (j : Nat) (a : BitVec 256) :
    (unpackWord (wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes).2 0).toNat % 2 ^ 40 ≠
      (unpackWord (Pk.repeatQ j a).2 0).toNat % 2 ^ 40 := by
  rw [wireCircuit_word0, packHdr0_low40, pkRepeat_word0]
  omega

/-- UNTESTED. A replay header with second index below 8 differs from the merge header in its low 40 bits. -/
theorem wireRep_low40_ne_merge (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) (h2 : idx2 < 8)
    (p : Startup.Node × Startup.Node) :
    (unpackWord (wireRep kind layer word1 idx1 idx2 j x).2 0).toNat % 2 ^ 40 ≠
      (unpackWord (Pk.merge p).2 0).toNat % 2 ^ 40 := by
  rw [wireRep_word0, packHdr0_low40, pkMerge_word0]
  omega

/-- UNTESTED. A replay header with second index below 8 differs from every repeat header in its low 40 bits. -/
theorem wireRep_low40_ne_repeat (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) (h2 : idx2 < 8)
    (r : Nat) (a : BitVec 256) :
    (unpackWord (wireRep kind layer word1 idx1 idx2 j x).2 0).toNat % 2 ^ 40 ≠
      (unpackWord (Pk.repeatQ r a).2 0).toNat % 2 ^ 40 := by
  rw [wireRep_word0, packHdr0_low40, pkRepeat_word0]
  omega

#print axioms pkMerge_word0
#print axioms pkRepeat_word0
#print axioms wireCircuit_low40_ne_merge
#print axioms wireCircuit_low40_ne_repeat
#print axioms wireRep_low40_ne_merge
#print axioms wireRep_low40_ne_repeat
end Alias29.Images.FieldTree
