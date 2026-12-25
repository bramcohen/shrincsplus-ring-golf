import Uniform2752CoverOtherLow

/-! Built in isolation before landing. Facts about the FULL joins (modulus 1) of `Trees.ht0/1/2`,
stated on `Trees` and `LeafAnswer` alone (no `FullReads`), for the hypotheses of
`coverOfLowAllPacked`:

* `n ≤ 9` for every full join (`fulls_n_le`); bottom joins (both children leaves) have child width
  8 / 3 / 8 in `ht0 / ht1 / ht2`, the only parent full joins (children are joins) are in `ht1`
  with child width 9 (`fulls_bottom`, `fulls_parent`).
* pool width: a bottom join reads leaf answers, so its pool width is `LeafAnswer.width t` for the
  leaf layer `t` (`119` or `120`, `leaf_width_range`); a parent join reads `parent` words, any
  pool width `≤ 120` works (`packed_parent`). `Trees` does not say which leaf layer `t` a bottom
  join belongs to; that stays the per-consumer choice of `t`.
* count: `full_count_le` (CoverOtherLow), and the list below has exactly that many members.

NOT proved: that each join is a `FullReads` (pool, view-determined selection): that is the
per-consumer construction. -/

namespace Uniform2752.LowClash
open Uniform2752.Trees
set_option autoImplicit false

namespace FullFacts

/-- A shape is a bare leaf. -/
def Shape.isLeaf : Uniform2752.Trees.Shape → Bool
  | .leaf _ => true
  | .join _ _ _ _ _ => false

/-- The full joins as `(bottom, child width n, output width t)`; `bottom` means both children
are leaves. -/
def fulls : Uniform2752.Trees.Shape → List (Bool × ℕ × ℕ)
  | .leaf _ => []
  | .join m n t a b =>
    (if m = 1 then [(Shape.isLeaf a && Shape.isLeaf b, n, t)] else []) ++ fulls a ++ fulls b

/-- The list has one entry per full join: `groups - scarcity`. -/
theorem fulls_length : ∀ i : Fin 3,
    (fulls (Uniform2752.Trees.ht i)).length =
      Uniform2752.Trees.groupCount i - Uniform2752.Trees.charges i := by
  decide +kernel

/-- Count `≤ 1023`: reuse. -/
theorem fulls_length_le (i : Fin 3) : (fulls (Uniform2752.Trees.ht i)).length ≤ 1023 := by
  rw [fulls_length]
  exact Uniform2752.LowClash.full_count_le i

/-- `n ≤ 9` for every full join of every tree. -/
theorem fulls_n_le : ∀ i : Fin 3, ∀ x ∈ fulls (Uniform2752.Trees.ht i), x.2.1 ≤ 9 := by
  decide +kernel

/-- Bottom full joins: child width 8 (`ht0`, `ht2`) or 3 (`ht1`). -/
theorem fulls_bottom : ∀ x ∈ fulls Uniform2752.Trees.ht0, x.1 = true ∧ x.2.1 = 8 := by
  decide +kernel

theorem fulls_bottom_ht2 : ∀ x ∈ fulls Uniform2752.Trees.ht2, x.1 = true ∧ x.2.1 = 8 := by
  decide +kernel

/-- `ht1`: bottom joins have child width 3, parent joins child width 9. -/
theorem fulls_ht1 : ∀ x ∈ fulls Uniform2752.Trees.ht1,
    (x.1 = true ∧ x.2.1 = 3) ∨ (x.1 = false ∧ x.2.1 = 9) := by
  decide +kernel

/-- Bottom joins read leaf answers: pool width `LeafAnswer.width t` is 119 or 120, so `≤ 120`
holds for both kinds of join. -/
theorem leaf_width_range (t : Fin 4) :
    Alias29.U2752.LeafAnswer.width t = 119 ∨ Alias29.U2752.LeafAnswer.width t = 120 :=
  Alias29.U2752.LeafAnswer.widths.2 t

theorem leaf_width_le (t : Fin 4) : Alias29.U2752.LeafAnswer.width t ≤ 120 := by
  rcases leaf_width_range t with h | h <;> omega

end FullFacts

#print axioms FullFacts.fulls_length
#print axioms FullFacts.fulls_length_le
#print axioms FullFacts.fulls_n_le
#print axioms FullFacts.fulls_bottom
#print axioms FullFacts.fulls_bottom_ht2
#print axioms FullFacts.fulls_ht1
#print axioms FullFacts.leaf_width_range
#print axioms FullFacts.leaf_width_le

end Uniform2752.LowClash
