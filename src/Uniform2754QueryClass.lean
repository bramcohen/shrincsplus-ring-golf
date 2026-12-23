import Uniform2754QuerySite
import Uniform2754PkMasked
import Uniform2754ColumnNodeAt

/-! UNTESTED. One decoder of the masked site separates every query family: bit 31 set marks a public-key call
(merge or repeat, class 16), otherwise the kind nibble is the class: 2 for a legal column site, 1 for a WOTS leaf
circuit call and 9 for a WOTS leaf replay call (second index below 8). Distinct classes give distinct masked
sites, so the families never share a masked site, for any masks, nodes and answers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images

/-- UNTESTED. Class of a masked site: 16 for bit 31 set, else the kind nibble. -/
def siteClass (W : Nat) : Nat := if W / 2 ^ 31 % 2 = 1 then 16 else W / 256 % 16

/-- UNTESTED. The merge call has class 16. -/
theorem siteClass_merge (p : Startup.Node × Startup.Node) : siteClass (querySite (Pk.merge p)) = 16 := by
  unfold siteClass querySite
  rw [pkMerge_word0]
  decide

/-- UNTESTED. Every repeat call has class 16. -/
theorem siteClass_repeat (j : Nat) (a : BitVec 256) : siteClass (querySite (Pk.repeatQ j a)) = 16 := by
  unfold siteClass querySite
  rw [pkRepeat_word0]
  have e : (0x80003a00 + 2 ^ 33 * j) % 2 ^ 64 % 2 ^ 40 / 2 ^ 31 % 2 = 1 := by omega
  rw [if_pos e]

/-- UNTESTED. A legal column site has class 2. -/
theorem siteClass_column {x : Alias29.Shortage.Site} (h : x.ok) : siteClass (querySite x.query) = 2 := by
  have t := Alias29.Shortage.Site.tag_fields h
  unfold siteClass querySite
  rw [Alias29.Shortage.Site.query_word0_toNat h]
  have e : ¬ (x.tag % 2 ^ 40 / 2 ^ 31 % 2 = 1) := by omega
  rw [if_neg e]
  omega

/-- UNTESTED. A WOTS leaf circuit call with second index below 8 has class 1. -/
theorem siteClass_leafCircuit (hb : 1 ≤ 1) (l w lf idx2 st : Nat) (es : List Node) (h2 : idx2 < 8) :
    siteClass (querySite (wireCircuit 1 hb KIND_WOTS_LEAF l w lf idx2 st es)) = 1 := by
  unfold siteClass querySite
  rw [wireCircuit_word0, packHdr0_low40]
  simp only [KIND_WOTS_LEAF, TAG_CIRCUIT]
  have e : ¬ ((0 % 256 + 1 % 16 * 2 ^ 8 + l % 16 * 2 ^ 12 + lf % 4096 * 2 ^ 16 + idx2 % 32 * 2 ^ 28 +
      st % 128 * 2 ^ 33) / 2 ^ 31 % 2 = 1) := by omega
  rw [if_neg e]
  omega

/-- UNTESTED. A WOTS leaf replay call with second index below 8 has class 9. -/
theorem siteClass_leafRep (l w lf idx2 j : Nat) (x : BitVec 256) (h2 : idx2 < 8) :
    siteClass (querySite (wireRep KIND_WOTS_LEAF l w lf idx2 j x)) = 9 := by
  unfold siteClass querySite
  rw [wireRep_word0, packHdr0_low40]
  simp only [KIND_WOTS_LEAF, KIND_REP, TAG_CIRCUIT]
  have e : ¬ ((0 % 256 + (1 + 8) % 16 * 2 ^ 8 + l % 16 * 2 ^ 12 + lf % 4096 * 2 ^ 16 + idx2 % 32 * 2 ^ 28 +
      j % 128 * 2 ^ 33) / 2 ^ 31 % 2 = 1) := by omega
  rw [if_neg e]
  omega

/-- UNTESTED. Queries of different classes have different masked sites. -/
theorem querySite_ne_of_class {q r : Query} (h : siteClass (querySite q) ≠ siteClass (querySite r)) :
    querySite q ≠ querySite r := fun e => h (congrArg siteClass e)

#print axioms siteClass_merge
#print axioms siteClass_repeat
#print axioms siteClass_column
#print axioms siteClass_leafCircuit
#print axioms siteClass_leafRep
#print axioms querySite_ne_of_class
end Alias29.Images.FieldTree
