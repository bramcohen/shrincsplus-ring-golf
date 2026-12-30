import ShrinkTrieRange2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

def offers (q u : Nat) (rad : Nat → Nat → Nat → Nat)
    (quota : Nat → List (Nat × Nat × Nat)) (j : Nat) (s : Mix.State) :=
  canonNat s.k fun k => canonNat (s.x+s.y) fun z =>
    canonNat s.h fun h => canonNat s.w fun w =>
      rawOffers q u rad quota j ⟨k,z,0,h,w⟩

theorem offers_eq (q u : Nat) (rad : Nat → Nat → Nat → Nat)
    (quota : Nat → List (Nat × Nat × Nat)) (j : Nat) (s : Mix.State) :
    offers q u rad quota j s = rawOffers q u rad quota j s := by
  simp only [offers, canonNat_eq, rawOffers, Nat.sub_zero, Nat.sub_sub,
    Nat.add_assoc, Nat.add_zero]

#print axioms offers_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
