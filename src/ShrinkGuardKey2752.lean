import ShrinkGuardAt2752

/-! Shrink2752.md, A guard key with no representative lookup. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
open ShrinkGuard2752 Uniform2754.ChainCompact
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def reprGuard (s : Mix.State) : Mix.State := ⟨s.k,s.x+s.y,0,s.h,s.w⟩

theorem repr_weights (q : ℕ) (s : Mix.State) : weights q (reprGuard s) = weights q s := by
  simp only [weights, reprGuard, Nat.sub_zero, Nat.sub_sub]

theorem repr_den (q : ℕ) (s : Mix.State) : guardDen q (reprGuard s) = guardDen q s := by
  simp only [guardDen, reprGuard, Nat.sub_zero, Nat.sub_sub]

theorem repr_num (q : ℕ) (g : NatBank) (s : Mix.State) :
    guardNumWith q g (reprGuard s) = guardNumWith q g s := by
  funext r
  rw [← bankDot, ← bankDot, repr_weights] <;> rfl

def guardLeaf (q : ℕ) (g : NatBank) (lo hi : ℕ) (s : Mix.State) :=
  let den := guardDen q s
  let top := ceilDiv (guardNumWith q g s 0) den
  let panel := (List.range 48).foldl (fun acc i =>
    acc + (ceilDiv (guardNumWith q g s (i + 1)) den <<< (144 * i))) 0
  (top, padPanel lo hi top panel)

theorem repr_leaf (q : ℕ) (g : NatBank) (lo hi : ℕ) (s : Mix.State) :
    guardLeaf q g lo hi (reprGuard s) = guardLeaf q g lo hi s := by
  simp only [guardLeaf, repr_den, repr_num]

def keyed (q : ℕ) (g : NatBank) (s : Mix.State) (tp : ℕ × ℕ) :=
  canonNat s.k fun k => canonNat (s.x+s.y) fun z =>
  canonNat s.h fun h => canonNat s.w fun w =>
  canonNat tp.1 fun top => canonNat tp.2 fun panel =>
    let a : Mix.State := ⟨k,z,0,h,w⟩
    test (weights q a) (bankRows g k) (pairLane (top,panel)) (guardDen q a)

theorem keyed_eq (q : ℕ) (g : NatBank) (s : Mix.State) (tp : ℕ × ℕ) :
    keyed q g s tp =
    test (weights q s) (bankRows g s.k) (pairLane tp) (guardDen q s) := by
  simp only [keyed, canonNat_eq]
  change test (weights q (reprGuard s)) (bankRows g s.k) (pairLane tp)
    (guardDen q (reprGuard s)) = _
  rw [repr_weights, repr_den]

def keyedAt (q : ℕ) (sb g : NatBank) (b : PairBank) (i : ℕ) :=
  let s := getState sb i
  if supportedB q 11 s then keyed q g s (b.get i) else true

theorem keyedAt_eq (q : ℕ) (sb g : NatBank) (b : PairBank) :
    keyedAt q sb g b = packedGuardAt q sb g b := by
  funext i
  simp only [keyedAt, keyed_eq, packedGuardAt]

#print axioms repr_weights
#print axioms repr_den
#print axioms repr_num
#print axioms repr_leaf
#print axioms keyed_eq
#print axioms keyedAt_eq
end Uniform2754.ChainDetailed.Product.CellCommon
