import ShrinkTrieTerms2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

def mark (q u capN j : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) : Nat :=
  (List.range (numStates capN)).foldl (fun mask i =>
    let s := getState sb i
    if supportedB q j s then
      (rawOffers q u rad quota j s).2.foldl
        (fun bits tm => bits ||| (1 <<< addr capN j s tm)) mask
    else mask) 0

def populate (mask : Nat) (f : Nat → Nat × Nat) : Nat → Nat → Nat → PairBank
  | 0, lo, _ =>
    if mask.testBit lo then
      let v := f lo
      .zero v.1 v.2
    else .empty
  | d+1, lo, st =>
    PairBank.mkBit (populate mask f d lo (2*st)) (populate mask f d (lo+st) (2*st))
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
