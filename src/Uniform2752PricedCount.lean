import Uniform2754CallsSearch
import Uniform2754Shortage
import Alias29Shortage
import Uniform2752Bridge

/-! Statement and proofs; built by the lead before landing.

The error count of the priced layer-0 tree `P16 := Uniform2754.Calls.shape .w16` (the analogue of `Alias29.Shortage.err4_tight`,
`Uniform2752Total1DTight.lean`, for the tree whose joins `Uniform2752.PricedShape.joins_eq` lists):
`err_priced : errF (1 / 2 ^ 126) (Uniform2754.Calls.shape .w16) ≤ 39 / 2 ^ 36`, by `errF_le` (`Alias29PortCaps.lean:106`) with the table
`L` of the six joins `(bits, child cap, own cap, weight)`. The tree is a binary tree whose two children are equal (`Owner.branch`), so `tot L`
counts the joins with multiplicities `1, 2, 4, 8, 16, 32` (root first, the two zero-width joins last).

* `jt_tight`: for `m ≤ 16000`, `pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10)` gives
  `jt (1 / 2 ^ 126) b m n ≤ 1023 / 2 ^ (e + 10) + 1 / 2 ^ 80`. It is `Alias29.Shortage.jt_small` (proof copied) with the final step
  `a4 ≤ 1 / 2 ^ 90 ≤ 1 / 2 ^ 80` kept instead of rounding the whole bound up to `1 / 2 ^ e`; this is needed because the four certified rows
  weigh exactly `(1 + 2 + 4) * 1023 / 2 ^ 46 + 8 * 1023 / 2 ^ 44 = 39 * 1023 / 2 ^ 46`, which is below `39 / 2 ^ 36`, whereas the rounded
  `1 / 2 ^ 36, 1 / 2 ^ 34` would sum to exactly `39 / 2 ^ 36` and leave no room for the zero-width joins.
* `node_root`, `node_first`, `node_second`, `node_owner`: the four joins `(7, 9667, 722181)`, `(9, 2319, 9667)`, `(9, 1183, 2319)`,
  `(8, 616, 1183)`, from `Uniform2754.Shortage.root`, `first`, `second`, `owner16` (`Uniform2754Shortage.lean:14-36`) through `jt_tight`.
* `node_zero_a`, `node_zero_b`: the zero-width joins `(0, 25, 616)`, `(0, 5, 25)`. `jt_zero` (`Alias29PortCaps.lean`) does NOT apply: it needs
  `n ≤ m * (m - 2)`, but `616 > 25 * 23` and `25 > 5 * 3`. They use `Alias29.Shortage.zero80` (`pT (Fin (2 ^ 0)) m m n ≤ 1023 / 2 ^ 90` for
  `n ≤ m * m`, true since `616 ≤ 625`, `25 ≤ 25`) and `jt_tight`, so each is `≤ 1023 / 2 ^ 90 + 1 / 2 ^ 80`.
* `err_priced`: weights at scale `2 ^ 200`: `1023 * 2 ^ 154 + 2 ^ 120` (three rows at `2 ^ -46`), `1023 * 2 ^ 156 + 2 ^ 120` (row `2 ^ -44`),
  `1023 * 2 ^ 110 + 2 ^ 120` (zero-width rows); total `911086419134382383993288788413984899517934240530432` (with multiplicities), which is
  `39 * 1023 / 2 ^ 46 + 63 * 2 ^ -80 + 48 * 1023 / 2 ^ 90` at scale one, and is `≤ 39 / 2 ^ 36`. X = 39: it fits.
* `err_priced_fits`: `errF (1 / 2 ^ 126) P16 + 1 / 2 ^ 80 ≤ (Uniform2752.Bridge.loss 0 : ℝ)`, in the shape of `err4_fits`.

Namespace: new, `Uniform2752.PricedCount`; `jt`, `errF`, `errF_le`, `pE_le` are used from `ShrincsGolfCandidate.Match(.Caps)`, `zero80` from `Alias29.Shortage`.

Constants that stay literals: the caps `722181, 9667, 2319, 1183, 616, 25, 5`, the widths `7, 9, 9, 8, 0, 0`, `κ = 1 / 2 ^ 126` (tree data and
rates of the 2,754 line; no function of the scan count). Named hypotheses: none.

Joint satisfiability: `err_priced` follows from the six `node_*` facts through `errF_le`, which follow from the four landed certificates
`Uniform2754.Shortage.root`, `first`, `second`, `owner16` and from `zero80`; no hypothesis is added. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Uniform2752.PricedCount
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open Alias29.SearchCost

theorem jt_tight (b m n e : ℕ) (hm : m ≤ 16000) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10)) :
    jt (1 / 2 ^ 126) b m n ≤ 1023 / 2 ^ (e + 10) + 1 / 2 ^ 80 := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have p1 : pE b m n ≤ 1 := (pE_le b m n).trans (by unfold pT; exact pr_le_one _)
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * 1) := by gcongr
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * 1) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ 80 := by norm_num
  unfold jt
  linarith

theorem node_root : jt (1 / 2 ^ 126) 7 9667 722181 ≤ ((1023 * 2 ^ 154 + 2 ^ 120 : ℕ) : ℝ) / 2 ^ 200 :=
  (jt_tight 7 9667 722181 36 (by norm_num) Uniform2754.Shortage.root).trans (by norm_num)

theorem node_first : jt (1 / 2 ^ 126) 9 2319 9667 ≤ ((1023 * 2 ^ 154 + 2 ^ 120 : ℕ) : ℝ) / 2 ^ 200 :=
  (jt_tight 9 2319 9667 36 (by norm_num) Uniform2754.Shortage.first).trans (by norm_num)

theorem node_second : jt (1 / 2 ^ 126) 9 1183 2319 ≤ ((1023 * 2 ^ 154 + 2 ^ 120 : ℕ) : ℝ) / 2 ^ 200 :=
  (jt_tight 9 1183 2319 36 (by norm_num) Uniform2754.Shortage.second).trans (by norm_num)

theorem node_owner : jt (1 / 2 ^ 126) 8 616 1183 ≤ ((1023 * 2 ^ 156 + 2 ^ 120 : ℕ) : ℝ) / 2 ^ 200 :=
  (jt_tight 8 616 1183 34 (by norm_num) Uniform2754.Shortage.owner16).trans (by norm_num)

theorem node_zero_a : jt (1 / 2 ^ 126) 0 25 616 ≤ ((1023 * 2 ^ 110 + 2 ^ 120 : ℕ) : ℝ) / 2 ^ 200 :=
  (jt_tight 0 25 616 80 (by norm_num) (Alias29.Shortage.zero80 25 616 (by norm_num) (by norm_num))).trans (by norm_num)

theorem node_zero_b : jt (1 / 2 ^ 126) 0 5 25 ≤ ((1023 * 2 ^ 110 + 2 ^ 120 : ℕ) : ℝ) / 2 ^ 200 :=
  (jt_tight 0 5 25 80 (by norm_num) (Alias29.Shortage.zero80 5 25 (by norm_num) (by norm_num))).trans (by norm_num)

theorem err_priced : errF (1 / 2 ^ 126) (Uniform2754.Calls.shape .w16) ≤ (39 : ℝ) / 2 ^ 36 := by
  refine (errF_le (1 / 2 ^ 126)
    [(7, 9667, 722181, 1023 * 2 ^ 154 + 2 ^ 120), (9, 2319, 9667, 1023 * 2 ^ 154 + 2 ^ 120),
     (9, 1183, 2319, 1023 * 2 ^ 154 + 2 ^ 120), (8, 616, 1183, 1023 * 2 ^ 156 + 2 ^ 120),
     (0, 25, 616, 1023 * 2 ^ 110 + 2 ^ 120), (0, 5, 25, 1023 * 2 ^ 110 + 2 ^ 120)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node_root, node_first, node_second, node_owner, node_zero_a, node_zero_b⟩) _
    911086419134382383993288788413984899517934240530432 (by decide +kernel)).trans ?_
  norm_num

/-- The bound fits the layer-0 allowance of the candidate. -/
theorem err_priced_fits :
    errF (1 / 2 ^ 126) (Uniform2754.Calls.shape .w16) + 1 / 2 ^ 80 ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  have h : (Uniform2752.Bridge.loss 0 : ℚ) = 39 / 2 ^ 36 + 1 / 2 ^ 80 := rfl
  have h1 := err_priced
  rw [h]
  push_cast
  linarith

#print axioms jt_tight
#print axioms node_root
#print axioms node_first
#print axioms node_second
#print axioms node_owner
#print axioms node_zero_a
#print axioms node_zero_b
#print axioms err_priced
#print axioms err_priced_fits

end Uniform2752.PricedCount
