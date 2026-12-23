import Uniform2754ColumnSiteWord
import Uniform2754PackHdrLeafKind

/-! UNTESTED. A column site header has kind field 2 (bits 8 to 11 of 0x3200), while the two WOTS leaf calls have kind
1 (circuit) and 9 (replay); so a legal column site query header never equals either leaf call header, for any masks,
nodes and answers. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Site

/-- UNTESTED. Bits 8 to 11 of word 0 of a legal column site are 2. -/
theorem word0_kind {x : Site} (h : x.ok) : ((x.words 0).toNat >>> 8) % 16 = 2 := by
  have s := word0_low40 h
  unfold Site.ok at h
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- UNTESTED. A legal column site header is never a WOTS leaf circuit header. -/
theorem word0_ne_leafCircuit {x : Site} (h : x.ok) (hb : 1 ≤ 1) (l w lf st : Nat) (es : List Node) :
    x.words 0 ≠ unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es).2 0 := by
  intro e
  have k : ((x.words 0).toNat >>> 8) % 16 =
      ((unpackWord (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es).2 0).toNat >>> 8) % 16 :=
    congrArg (fun b : BitVec 64 => (b.toNat >>> 8) % 16) e
  rw [word0_kind h, wireCircuit_word0, packHdr0_kind_field] at k
  simp only [KIND_WOTS_LEAF] at k
  omega

/-- UNTESTED. A legal column site header is never a WOTS leaf replay header. -/
theorem word0_ne_leafRep {x : Site} (h : x.ok) (l w lf st : Nat) (a : BitVec 256) :
    x.words 0 ≠ unpackWord (wireRep KIND_WOTS_LEAF l w lf 0 st a).2 0 := by
  intro e
  have k : ((x.words 0).toNat >>> 8) % 16 =
      ((unpackWord (wireRep KIND_WOTS_LEAF l w lf 0 st a).2 0).toNat >>> 8) % 16 :=
    congrArg (fun b : BitVec 64 => (b.toNat >>> 8) % 16) e
  rw [word0_kind h, wireRep_word0, packHdr0_kind_field] at k
  simp only [KIND_WOTS_LEAF, KIND_REP] at k
  omega

#print axioms word0_kind
#print axioms word0_ne_leafCircuit
#print axioms word0_ne_leafRep
end Site
end
end Alias29.Shortage
