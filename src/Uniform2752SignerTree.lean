import Uniform2752Trees
import Uniform2752SignerShapes
import Uniform2752Loop2752
import Uniform2752Fold

/-! Statement and proofs; built by the lead before landing.

The signer's loop tree `Tr` of the three 2,752 candidate trees `Uniform2752.Trees.ht 0, 1, 2`
(layers 1 to 3), read off the `Trees.Shape` with no hypothesis.

Statements (all proved below with no hypothesis, by structural lemmas on abstract data and by
`decide +kernel` on the three small trees; no `simp` on the big widths):

1. `ofShape bits : Trees.Shape → Tr`: `join m n t a b ↦ Tr.join (bits m) t ..` (the `Tr` node width is
   the Shape's OUTPUT width `t`), `leaf n ↦ Tr.tip n`. `signerTree i := ofShape bitsOf (Trees.ht i)`.
   The match-bit field of `Tr.join` is NOT determined by the shape. `bitsOf m` (ceiling of
   `log2 m`, `0` for `m ≤ 1`) is a CHOSEN stand-in; the `mBit` table of `Alias29.Cycles`
   (6, 8, 9, 7, 6, 5, 5, ...) is not the log of the moduli (124, 512, 512, 128, ... for HT0), so the bit
   field is a parameter-like choice and no theorem below depends on it: every statement is proved
   for `ofShape bits` with `bits` arbitrary where it can be, and the concrete ones do not
   evaluate `bits`.
2. (a) `signerTree_offers`: `OffersCount (i + 1) (signerTree i)` for `i = 0, 1, 2`
   (from `Trees.out_ht` and `JoinTails.root_offers`; abstract lemma `ofShape_offers`).
   (b) `capsLeft_zero/one/two`: the caps along the left spine, `capsLeft (signerTree i) =
   (JoinTails.widths i).toList ++ [tail]` with tails `[8]`, `[9, 3]`, `[8]`;
   `capsLeft_take`: the first nine caps are `JoinTails.widths i` for `i = 0, 1, 2`.
   HT1 short branch: `capsPath_one_short`: the right-right-right-right path of `signerTree 1`
   ends in the subtree `next (full base 81)` which skips the 69 layer:
   caps `[1090041, 9270, 2283, 1185, 627, 344, 140, 81, 9, 3]` (ten, one fewer than the left
   spine `... 81, 69, 9, 3`).
   (c) `treeHeight` (joins on the longest path) `= 9, 10, 9` (`height_zero/one/two`),
   `tipWidthLeft = 8, 3, 8`, number of nodes `1023, 1983, 1023`.
   (d) `entryBytes` (24 bytes times the room of every non-root node; room `2 * cap` for a join, the
   width `r` for a tip) of the three trees is `4481184, 4801536, 4752768`. All three EXCEED
   `4177920 = 0x58c000 - 0x190000` (`Alias29.Cycles.memoryOK`): the excesses are
   `303264, 623616, 574848` (`entryBytes_zero/one/two`). So the candidate trees as shapes do not
   fit the entry region; no slack, three overruns.
3. `shape2752_eq`: `Uniform2752.SignerShapes.shape2752 t nd m d i = Alias29.Images.FieldTree.Sr.shape
   t nd m d i` for `t ≠ 1` (the two top tables `mTop2752` / `mTop` differ only at index 1), and
   `htShape2752_eq` for `l ≠ 1`.

Not touched: `Fits`, `MsCase`, `MsSpec3`. Not claimed: that `shape2752` is the candidate tree (it is
not; its caps, nonce ranges and depth are still those of the 2,754 profile). -/

set_option autoImplicit false

namespace Uniform2752.SignerTree

open Alias29.Images.FieldTree.Sr

/-- Chosen stand-in for the match-bit field of `Tr.join`: the ceiling of `log2` of the modulus
(`0` for modulus `≤ 1`). Not derived from the shape; see the module docstring. -/
def bitsOf (m : ℕ) : ℕ := if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

/-- The loop tree of a shape: the node width is the output width `t` of the join, a leaf is a tip
of its width. The match bits are the parameter `bits` applied to the modulus. -/
def ofShape (bits : ℕ → ℕ) : Uniform2752.Trees.Shape → Tr
  | .leaf n => .tip n
  | .join m _ t a b => .join (bits m) t (ofShape bits a) (ofShape bits b)

/-- The signer's tree of layer `i + 1`. -/
def signerTree (i : Fin 3) : Tr := ofShape bitsOf (Uniform2752.Trees.ht i)

/-- Caps down the left spine, ending with the tip width. -/
def capsLeft : Tr → List ℕ
  | .tip r => [r]
  | .join _ n l _ => n :: capsLeft l

/-- Caps along a path (`false` left, `true` right) and then down the left spine. -/
def capsPath : List Bool → Tr → List ℕ
  | [], t => capsLeft t
  | _ :: _, .tip r => [r]
  | b :: bs, .join _ n l r => n :: capsPath bs (if b then r else l)

/-- Joins on the longest path. -/
def treeHeight : Tr → ℕ
  | .tip _ => 0
  | .join _ _ l r => max (treeHeight l) (treeHeight r) + 1

/-- Width of the tip at the end of the left spine. -/
def tipWidthLeft : Tr → ℕ
  | .tip r => r
  | .join _ _ l _ => tipWidthLeft l

def treeNodes : Tr → ℕ
  | .tip _ => 1
  | .join _ _ l r => treeNodes l + treeNodes r + 1

/-- Entry room of a node: twice the cap for a join, the width for a tip. -/
def nodeRoom : Tr → ℕ
  | .tip r => r
  | .join _ n _ _ => 2 * n

/-- Bytes of the entries of a node and of everything below it (24 bytes per entry). -/
def subBytes : Tr → ℕ
  | .tip r => 24 * r
  | .join _ n l r => 24 * (2 * n) + subBytes l + subBytes r

/-- Bytes of the entries of every non-root node. -/
def entryBytes : Tr → ℕ
  | .tip _ => 0
  | .join _ _ l r => subBytes l + subBytes r

/-- Is the shape a join. -/
def isJoinShape : Uniform2752.Trees.Shape → Bool
  | .leaf _ => false
  | .join _ _ _ _ _ => true

/-! ### Abstract lemmas -/

theorem ofShape_cap (bits : ℕ → ℕ) (s : Uniform2752.Trees.Shape) :
    (ofShape bits s).cap = s.out := by
  cases s with
  | leaf n => rfl
  | join m n t a b => rfl

theorem ofShape_offers (bits : ℕ → ℕ) (L : ℕ) (s : Uniform2752.Trees.Shape)
    (hj : isJoinShape s = true) (h : s.out = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (ofShape bits s) := by
  cases s with
  | leaf n => exact absurd hj (by simp [isJoinShape])
  | join m n t a b =>
    have h' : t = (Uniform2752.CountScreen.data L).offers := h
    refine ⟨bits m, ofShape bits a, ofShape bits b, ?_⟩
    show Tr.join (bits m) t (ofShape bits a) (ofShape bits b) = _
    rw [h']

theorem isJoinShape_ht : ∀ i : Fin 3, isJoinShape (Uniform2752.Trees.ht i) = true := by
  decide +kernel

/-! ### (2a) The offers count -/

theorem signerTree_offers (i : Fin 3) :
    Uniform2752.Loop2752.OffersCount (i.val + 1) (signerTree i) :=
  ofShape_offers bitsOf (i.val + 1) (Uniform2752.Trees.ht i) (isJoinShape_ht i)
    ((Uniform2752.Trees.out_ht i).trans (Uniform2752.JoinTails.root_offers i))

theorem signerTree_offers_zero : Uniform2752.Loop2752.OffersCount 1 (signerTree 0) :=
  signerTree_offers 0

theorem signerTree_offers_one : Uniform2752.Loop2752.OffersCount 2 (signerTree 1) :=
  signerTree_offers 1

theorem signerTree_offers_two : Uniform2752.Loop2752.OffersCount 3 (signerTree 2) :=
  signerTree_offers 2

/-! ### (2b) The caps -/

theorem capsLeft_zero :
    capsLeft (signerTree 0) = (Uniform2752.JoinTails.widths 0).toList ++ [8] := by
  decide +kernel

theorem capsLeft_one :
    capsLeft (signerTree 1) = (Uniform2752.JoinTails.widths 1).toList ++ [9, 3] := by
  decide +kernel

theorem capsLeft_two :
    capsLeft (signerTree 2) = (Uniform2752.JoinTails.widths 2).toList ++ [8] := by
  decide +kernel

theorem capsLeft_take : ∀ i : Fin 3,
    (capsLeft (signerTree i)).take 9 = (Uniform2752.JoinTails.widths i).toList := by
  decide +kernel

/-- The HT1 short branch (right, right, right, right from the root): the 69 layer is skipped. -/
theorem capsPath_one_short :
    capsPath [true, true, true, true] (signerTree 1) =
      [1090041, 9270, 2283, 1185, 627, 344, 140, 81, 9, 3] := by
  decide +kernel

/-! ### (2c) Height and tip width -/

theorem height_zero : treeHeight (signerTree 0) = 9 := by decide +kernel
theorem height_one : treeHeight (signerTree 1) = 10 := by decide +kernel
theorem height_two : treeHeight (signerTree 2) = 9 := by decide +kernel

theorem tipWidth_zero : tipWidthLeft (signerTree 0) = 8 := by decide +kernel
theorem tipWidth_one : tipWidthLeft (signerTree 1) = 3 := by decide +kernel
theorem tipWidth_two : tipWidthLeft (signerTree 2) = 8 := by decide +kernel

theorem nodes_zero : treeNodes (signerTree 0) = 1023 := by decide +kernel
theorem nodes_one : treeNodes (signerTree 1) = 1983 := by decide +kernel
theorem nodes_two : treeNodes (signerTree 2) = 1023 := by decide +kernel

/-! ### (2d) The entry bytes against the entry region -/

/-- The entry region of `Alias29.Cycles.memoryOK`: `0x58c000 - 0x190000`. -/
theorem entry_limit : (0x58c000 - 0x190000 : ℕ) = 4177920 := by decide

theorem entryBytes_zero :
    entryBytes (signerTree 0) = 4481184 ∧ 4177920 < entryBytes (signerTree 0) ∧
      entryBytes (signerTree 0) - 4177920 = 303264 := by decide +kernel

theorem entryBytes_one :
    entryBytes (signerTree 1) = 4801536 ∧ 4177920 < entryBytes (signerTree 1) ∧
      entryBytes (signerTree 1) - 4177920 = 623616 := by decide +kernel

theorem entryBytes_two :
    entryBytes (signerTree 2) = 4752768 ∧ 4177920 < entryBytes (signerTree 2) ∧
      entryBytes (signerTree 2) - 4177920 = 574848 := by decide +kernel

/-! ### (2e) `entryBytes` is 24 times `Tr.hard` -/

theorem subBytes_eq_hardAt : ∀ t : Tr, subBytes t = 24 * Tr.hardAt t
  | .tip _ => rfl
  | .join _ _ l r => by
    simp only [subBytes, Tr.hardAt, subBytes_eq_hardAt l, subBytes_eq_hardAt r]
    omega

theorem entryBytes_eq_hard : ∀ t : Tr, entryBytes t = 24 * Tr.hard t
  | .tip _ => rfl
  | .join _ _ l r => by
    simp only [entryBytes, Tr.hard, subBytes_eq_hardAt l, subBytes_eq_hardAt r]
    omega

theorem hard_zero : Tr.hard (signerTree 0) = 186716 := by
  have h := entryBytes_eq_hard (signerTree 0)
  have e := entryBytes_zero.1
  omega

theorem hard_one : Tr.hard (signerTree 1) = 200064 := by
  have h := entryBytes_eq_hard (signerTree 1)
  have e := entryBytes_one.1
  omega

theorem hard_two : Tr.hard (signerTree 2) = 198032 := by
  have h := entryBytes_eq_hard (signerTree 2)
  have e := entryBytes_two.1
  omega

/-! ### (2f) The tips against `Fold.mNonce` (8, 3, 8) -/

/-- Tip width at the end of the left spine is `mNonce`. -/
theorem tip_eq_mNonce : ∀ i : Fin 3,
    tipWidthLeft (signerTree i) = Uniform2752.Fold.mNonce i.val := by
  intro i
  match i with
  | ⟨0, _⟩ => exact tipWidth_zero
  | ⟨1, _⟩ => exact tipWidth_one
  | ⟨2, _⟩ => exact tipWidth_two

/-- HT1 short branch: its tip (last cap of the path) is also `mNonce 1 = 3`. -/
theorem tip_short_eq_mNonce :
    (capsPath [true, true, true, true] (signerTree 1)).getLast? =
      some (Uniform2752.Fold.mNonce 1) := by
  rw [capsPath_one_short]
  rfl

/-! ### (3) `shape2752` against `shape` -/

theorem mTop2752_eq (l : ℕ) (h : l ≠ 1) :
    Uniform2752.SignerShapes.mTop2752 l = mTop l := by
  match l, h with
  | 0, _ => rfl
  | 1, h => exact absurd rfl h
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | l + 5, _ =>
    first
    | rfl
    | simp [Uniform2752.SignerShapes.mTop2752, mTop]

theorem shape2752_eq (t nd : ℕ) (ht : t ≠ 1) :
    ∀ m d i : ℕ, Uniform2752.SignerShapes.shape2752 t nd m d i = shape t nd m d i := by
  intro m
  induction m with
  | zero => intro d i; rfl
  | succ m ih =>
    intro d i
    simp only [Uniform2752.SignerShapes.shape2752, shape, mTop2752_eq t ht, ih]

theorem htShape2752_eq (l : ℕ) (h : l ≠ 1) :
    Uniform2752.SignerShapes.htShape2752 l = htShape l := by
  unfold Uniform2752.SignerShapes.htShape2752 htShape
  exact shape2752_eq l _ h _ _ _

#print axioms signerTree_offers
#print axioms capsLeft_zero
#print axioms capsLeft_one
#print axioms capsLeft_two
#print axioms capsLeft_take
#print axioms capsPath_one_short
#print axioms height_zero
#print axioms height_one
#print axioms height_two
#print axioms tipWidth_zero
#print axioms tipWidth_one
#print axioms tipWidth_two
#print axioms nodes_zero
#print axioms nodes_one
#print axioms nodes_two
#print axioms entryBytes_zero
#print axioms entryBytes_one
#print axioms entryBytes_two
#print axioms entryBytes_eq_hard
#print axioms hard_zero
#print axioms hard_one
#print axioms hard_two
#print axioms tip_eq_mNonce
#print axioms tip_short_eq_mNonce
#print axioms shape2752_eq
#print axioms htShape2752_eq

end Uniform2752.SignerTree
