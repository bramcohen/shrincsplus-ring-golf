import Mathlib.Tactic.Eval
import Uniform2752SidesFastDP

/-! # Kernel-checked `eval%` table verification for `g = 13` (`SidesFastDP`) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace FastLit
open Lean

private def listNatToFastExpr : List ℕ → Expr
  | [] => mkApp (.const ``List.nil [Level.zero]) (.const ``Nat [])
  | x :: xs =>
    mkApp3 (.const ``List.cons [Level.zero]) (.const ``Nat [])
      (mkRawNatLit x) (listNatToFastExpr xs)

private def trieToFastExpr : Trie → Expr
  | .nil => .const ``Trie.nil []
  | .leaf v => mkApp (.const ``Trie.leaf []) (listNatToFastExpr v)
  | .node l r => mkApp2 (.const ``Trie.node []) (trieToFastExpr l) (trieToFastExpr r)

scoped instance (priority := high) trieToExpr : ToExpr Trie where
  toTypeExpr := .const ``Trie []
  toExpr := trieToFastExpr
end FastLit

open scoped FastLit in
private def left13 : Trie := eval% (spec 13 12).rows

open scoped FastLit in
private def right13 : Trie := eval% (spec 13 13).rows

private theorem l0 : (spec 13 12).sliceOK left13 1 128 = true := by decide +kernel
private theorem l1 : (spec 13 12).sliceOK left13 128 256 = true := by decide +kernel
private theorem l2 : (spec 13 12).sliceOK left13 256 384 = true := by decide +kernel
private theorem l3 : (spec 13 12).sliceOK left13 384 512 = true := by decide +kernel
private theorem l4 : (spec 13 12).sliceOK left13 512 640 = true := by decide +kernel
private theorem l5 : (spec 13 12).sliceOK left13 640 768 = true := by decide +kernel
private theorem l6 : (spec 13 12).sliceOK left13 768 896 = true := by decide +kernel
private theorem l7 : (spec 13 12).sliceOK left13 896 1024 = true := by decide +kernel
private theorem l8 : (spec 13 12).sliceOK left13 1024 1152 = true := by decide +kernel
private theorem l9 : (spec 13 12).sliceOK left13 1152 1280 = true := by decide +kernel
private theorem l10 : (spec 13 12).sliceOK left13 1280 1408 = true := by decide +kernel
private theorem l11 : (spec 13 12).sliceOK left13 1408 1536 = true := by decide +kernel
private theorem l12 : (spec 13 12).sliceOK left13 1536 1664 = true := by decide +kernel
private theorem l13 : (spec 13 12).sliceOK left13 1664 1792 = true := by decide +kernel
private theorem l14 : (spec 13 12).sliceOK left13 1792 1920 = true := by decide +kernel
private theorem l15 : (spec 13 12).sliceOK left13 1920 2048 = true := by decide +kernel

private theorem r0 : (spec 13 13).sliceOK right13 1 128 = true := by decide +kernel
private theorem r1 : (spec 13 13).sliceOK right13 128 256 = true := by decide +kernel
private theorem r2 : (spec 13 13).sliceOK right13 256 384 = true := by decide +kernel
private theorem r3 : (spec 13 13).sliceOK right13 384 512 = true := by decide +kernel
private theorem r4 : (spec 13 13).sliceOK right13 512 640 = true := by decide +kernel
private theorem r5 : (spec 13 13).sliceOK right13 640 768 = true := by decide +kernel
private theorem r6 : (spec 13 13).sliceOK right13 768 896 = true := by decide +kernel
private theorem r7 : (spec 13 13).sliceOK right13 896 1024 = true := by decide +kernel
private theorem r8 : (spec 13 13).sliceOK right13 1024 1152 = true := by decide +kernel
private theorem r9 : (spec 13 13).sliceOK right13 1152 1280 = true := by decide +kernel
private theorem r10 : (spec 13 13).sliceOK right13 1280 1408 = true := by decide +kernel
private theorem r11 : (spec 13 13).sliceOK right13 1408 1536 = true := by decide +kernel
private theorem r12 : (spec 13 13).sliceOK right13 1536 1664 = true := by decide +kernel
private theorem r13 : (spec 13 13).sliceOK right13 1664 1792 = true := by decide +kernel
private theorem r14 : (spec 13 13).sliceOK right13 1792 1920 = true := by decide +kernel
private theorem r15 : (spec 13 13).sliceOK right13 1920 2048 = true := by decide +kernel

private theorem cost13 : costNat 13 left13 right13 = fastCostNum 13 := by decide +kernel

theorem fastCost_13 : fastCostNat 13 = fastCostNum 13 :=
  fastCostNat_eq_of_good 13 (by decide)
    (good_of_slices16 _ _ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15)
    (good_of_slices16 _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15)
    cost13

#print axioms fastCost_13
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides
