import Alias29PkCore
import Alias29TreeHash
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
set_option maxHeartbeats 400000

/-- UNTESTED. `Pk.merge` has header word 0 = 0x80003200 = packHdr0 0 2 3 0 8 0 0: the field idx2
sits alone in bits 28 to 32, so any header with idx2 < 8 differs from it, whatever the other
fields (tag, kind, layer, idx1, step, hiMask) are. -/
theorem packHdr0_ne_merge_header (tag kind layer idx1 idx2 step hi : Nat) (h : idx2 < 8) :
    packHdr0 tag kind layer idx1 idx2 step hi ≠ 0x80003200#64 := by
  intro e
  have q := congrArg BitVec.toNat e
  have c : (0x80003200#64 : BitVec 64).toNat = 2147496448 := rfl
  rw [c] at q
  unfold packHdr0 at q
  rw [BitVec.toNat_ofNat] at q
  omega

/-- UNTESTED. A circuit query whose idx2 is below 8 is never the `Pk.merge` query of any pair. -/
theorem wireCircuit_ne_merge (blocks : Nat) (hb : 1 ≤ blocks) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) (p : Startup.Node × Startup.Node) (h : idx2 < 8) :
    wireCircuit blocks hb kind layer word1 idx1 idx2 step nodes ≠ Pk.merge p := by
  intro e
  have a := congrArg (fun q => unpackWord q.2 0) e
  change unpackWord (mkQuery blocks hb _).2 0 = unpackWord (Pk.merge p).2 0 at a
  rw [query_word blocks hb _ (show 0 < 8 * blocks by omega)] at a
  have b : unpackWord (Pk.merge p).2 0 = 0x80003200#64 := by
    rw [Pk.merge, query_word 1 (by decide) _ (show 0 < 8 * 1 by omega)]
    rfl
  rw [b] at a
  first | rw [if_pos rfl] at a | skip
  exact packHdr0_ne_merge_header TAG_CIRCUIT kind layer idx1 idx2 step _ h (by simpa [wireCircuit] using a)
#print axioms packHdr0_ne_merge_header
#print axioms wireCircuit_ne_merge
end Alias29.Images.FieldTree
