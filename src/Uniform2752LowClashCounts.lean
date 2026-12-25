import Uniform2752LowClash
import Uniform2752TreeSites

/-! Cardinality facts of the candidate trees that feed `LowClash.tree_low` (draft, not built).

A join `join m n t a b` has two children of width `n`, so it has `2 * n` selected addresses.
Root: `2 * 10988 = 21976` (tree 2).  Charged non-root: depth 1 of tree 2, `2 * 2482 = 4964`.
Full joins (modulus 1): the largest child width is `9` (tree 1), so `2 * 9 = 18`.
`4964` and `18` are NOT bounds of `JoinTails.widths` alone: they need the shape (which joins sit
at which depth), so they are stated through `Shape.joinList`. -/

namespace Uniform2752.LowClashCounts
open Uniform2752.Trees Uniform2752.Trees.Shape Uniform2752.JoinTails
set_option autoImplicit false

/-- `(modulus, number of selected addresses = 2 * child width)` of every join. -/
def _root_.Uniform2752.Trees.Shape.joinList : Shape → List (ℕ × ℕ)
  | .leaf _ => []
  | .join m n _ a b => (m, 2 * n) :: (Uniform2752.Trees.Shape.joinList a ++ Uniform2752.Trees.Shape.joinList b)

/-- The joins strictly below the root. -/
def _root_.Uniform2752.Trees.Shape.belowRoot : Shape → List (ℕ × ℕ)
  | .leaf _ => []
  | .join _ _ _ a b => Shape.joinList a ++ Shape.joinList b

/-- Addresses of the root join. -/
def _root_.Uniform2752.Trees.Shape.rootAddr : Shape → ℕ
  | .leaf _ => 0
  | .join _ n _ _ _ => 2 * n

/-! (1) Counts. -/

theorem groupCount_le (i : Fin 3) : groupCount i ≤ 1023 := by fin_cases i <;> decide

/-- charged joins other than the root (the root is charged: modulus `124 / 78 / 90`). -/
theorem charges_pred_le (i : Fin 3) : charges i - 1 ≤ 254 := by fin_cases i <;> decide

theorem groups_le (i : Fin 3) : (ht i).groups ≤ 1023 := by
  rw [(counts i).2]; exact groupCount_le i

/-! (2) Widths. -/

theorem root_width : 21976 = 2 * 10988 := by norm_num
theorem charged_width : 4964 = 2 * 2482 := by norm_num
theorem root_width_widths : (widths 2).get 1 = 10988 := by decide +kernel
theorem charged_width_widths : (widths 2).get 2 = 2482 := by decide +kernel

/-- Root addresses are `2 * widths i 1`, at most `21976` (values `21222 / 18540 / 21976`). -/
theorem rootAddr_eq : ∀ i : Fin 3, (ht i).rootAddr = 2 * (widths i).get 1 := by decide +kernel
theorem rootAddr_le : ∀ i : Fin 3, (ht i).rootAddr ≤ 21976 := by decide +kernel

/-- Charged joins below the root: at most `2 * widths i 2` (`4860 / 4566 / 4964`), so `≤ 4964`. -/
theorem charged_addr_le : ∀ i : Fin 3, ∀ x ∈ (ht i).belowRoot, x.1 ≠ 1 → x.2 ≤ 4964 := by
  decide +kernel
theorem charged_addr_eq : ∀ i : Fin 3, ∀ x ∈ (ht i).belowRoot, x.1 ≠ 1 →
    x.2 ≤ 2 * (widths i).get 2 := by decide +kernel

/-- Full joins (modulus 1): at most `18` (maxima `16 / 18 / 16`; `18` comes from tree 1 only). -/
theorem full_addr_le : ∀ i : Fin 3, ∀ x ∈ (ht i).joinList, x.1 = 1 → x.2 ≤ 18 := by
  decide +kernel

/-- No root-level join below the root is full-and-large, and the root is charged. -/
theorem root_charged : ∀ i : Fin 3, ∀ m n t a b, ht i = .join m n t a b → m ≠ 1 := by
  intro i; fin_cases i <;> intro m n t a b h <;> simp [ht, ht0, ht1, ht2, level, full] at h <;>
    omega

/-! (3) The package for `tree_low`. -/

/-- The cardinality hypotheses of `LowClash.tree_low`, for joins `J` with address counts `w`. -/
structure TreeShape (J : Type) [DecidableEq J] (w : J → ℕ) where
  R : Finset J
  C : Finset J
  F : Finset J
  cover : ∀ a, a ∈ R ∨ a ∈ C ∨ a ∈ F
  hR : R.card ≤ 1
  hC : C.card ≤ 254
  hF : F.card ≤ 1023
  wR : ∀ a ∈ R, w a ≤ 21976
  wC : ∀ a ∈ C, w a ≤ 4964
  wF : ∀ a ∈ F, w a ≤ 18

open Uniform2752.LowClash in
/-- `tree_low` from a `TreeShape` on the selected-address counts. -/
theorem tree_low_of_shape {Ω : Type} [Fintype Ω] {J : Type} [Fintype J] [DecidableEq J]
    {M : J → ℕ} (joins : (a : J) → LowJoin Ω (M a)) (hM : ∀ a, 2^119 ≤ M a)
    (s : TreeShape J (fun a => Fintype.card (joins a).I)) :
    ShrincsGolfCandidate.Match.pr (clash joins) ≤ 1 / 2^86 :=
  tree_low joins hM s.R s.C s.F s.cover s.hR s.hC s.hF s.wR s.wC s.wF

end Uniform2752.LowClashCounts

#print axioms Uniform2752.LowClashCounts.groupCount_le
#print axioms Uniform2752.LowClashCounts.charges_pred_le
#print axioms Uniform2752.LowClashCounts.groups_le
#print axioms Uniform2752.LowClashCounts.root_width
#print axioms Uniform2752.LowClashCounts.charged_width
#print axioms Uniform2752.LowClashCounts.root_width_widths
#print axioms Uniform2752.LowClashCounts.charged_width_widths
#print axioms Uniform2752.LowClashCounts.rootAddr_eq
#print axioms Uniform2752.LowClashCounts.rootAddr_le
#print axioms Uniform2752.LowClashCounts.charged_addr_le
#print axioms Uniform2752.LowClashCounts.charged_addr_eq
#print axioms Uniform2752.LowClashCounts.full_addr_le
#print axioms Uniform2752.LowClashCounts.root_charged
#print axioms Uniform2752.LowClashCounts.tree_low_of_shape
