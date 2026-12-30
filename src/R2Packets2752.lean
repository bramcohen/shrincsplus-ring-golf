import R2PacketPairs2752
import R2PacketHigh2752
import R2PacketReads2752

/-! See R2PacketReads2752.md and R2Packets2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

open ShrincsGolf
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders (Label)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom position widen)
open Alias29.U2752.MaskClasses (joinWords joinPacket join_match)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords)

private theorem mergeSum (w : Nat → BitVec 64) :
    mkQuery 1 (by decide) w =
      (⟨0,BitVec.ofNat 512 (∑ j ∈ Finset.range 8, (w j).toNat * 2 ^ (64 * j))⟩ : Query) := by
  unfold mkQuery packWords
  rw [BitVec.cast_ofNat] <;> rfl

theorem join_matches_atom (p : Place) (h : Fin 5) (i : Fin 32) (x y : Label) :
    joinPacket h.val i.val (position p).val x.val y.val = Atom.query p (.merge h i x y) := by
  have eq := join_match (position p) h i (widen x) (widen y) x.isLt y.isLt
  exact (mergeSum (joinWords h.val i.val (position p).val x.val y.val)).trans
    (congrArg (fun n : Nat => (⟨0,BitVec.ofNat 512 n⟩ : Query)) eq)

#print axioms mergeSum
#print axioms join_matches_atom
end Uniform2752.Reuse.Mask.LogRows
end
