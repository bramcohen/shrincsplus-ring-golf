import Uniform2752FinalPProductStore
import Uniform2752FinalPProductCellBounds
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Offers where
 payment : ℕ → Mix.State → ℚ
 items : ℕ → Mix.State → List Item
theorem laneMix_mono' {V W : Page} (j : ℕ) (s : Mix.State) (r shift : ℕ) {E : ℕ → ℚ}
  (hE : ∀ ν, 0 ≤ E ν) (h : ∀ r', r' ≤ 48 → V j s r' ≤ W j s r') :
  laneMix V j s r shift E ≤ laneMix W j s r shift E := by
 unfold laneMix
 refine add_le_add (mul_le_mul_of_nonneg_left (h 0 (by norm_num)) (hE _)) (sum_le_sum fun ν _ => ?_)
 exact mul_le_mul_of_nonneg_left (h _ (cl_le _ _)) (hE _)
theorem Item.value_mono' {V W : Page} (j r : ℕ) (it : Item) (hwt : 0 ≤ it.wt)
  (hE : ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν) (h : ∀ p ∈ it.succ, ∀ r', r' ≤ 48 → V j p.1 r' ≤ W j p.1 r') :
  it.value V j r ≤ it.value W j r := by
 unfold Item.value
 refine mul_le_mul_of_nonneg_left ?_ hwt
 apply List.sum_le_sum
 intro p hp
 exact laneMix_mono' j p.1 r it.shift (hE p hp) (h p hp)
theorem stepSum_mono' {V W : Page} (j r : ℕ) (payment : ℚ) (items : List Item)
  (hwt : ∀ it ∈ items, 0 ≤ it.wt) (hE : ∀ it ∈ items, ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν)
  (h : ∀ it ∈ items, ∀ p ∈ it.succ, ∀ r', r' ≤ 48 → V j p.1 r' ≤ W j p.1 r') :
  stepSum V j r payment items ≤ stepSum W j r payment items := by
 unfold stepSum
 refine add_le_add le_rfl (List.sum_le_sum ?_)
 intro it hit
 exact it.value_mono' j r (hwt it hit) (hE it hit) (h it hit)
structure Receipt (q : ℕ) (V : Page) (O : Offers) (G : Mix.State → ℕ → ℚ) : Prop where
 nz : ∀ j, j ≤ 11 → ∀ s, Supported q j s → ∀ r, r ≤ 48 → 0 ≤ V j s r
 anti : ∀ j, j ≤ 11 → ∀ s, Supported q j s → ∀ r, r < 48 → V j s (r+1) ≤ V j s r
 wt : ∀ j, j < 11 → ∀ s, Supported q j s → ∀ it ∈ O.items j s,
  0 ≤ it.wt ∧ ∀ p ∈ it.succ, Supported q (j+1) p.1 ∧ ∀ ν, 0 ≤ p.2 ν
 step : ∀ j, j < 11 → ∀ s, Supported q j s → ∀ r, r ≤ 48 →
  StepHolds V j s r (O.payment j s) (O.items j s)
 last : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → G s r ≤ V 11 s r
structure Model (q : ℕ) (O : Offers) (G : Mix.State → ℕ → ℚ) (Cst : Page) : Prop where
 term : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → Cst 11 s r ≤ G s r
 recur : ∀ j, j < 11 → ∀ s, Supported q j s → ∀ r, r ≤ 48 →
  2^68 * Cst j s r ≤ stepSum Cst (j+1) r (O.payment j s) (O.items j s)
theorem Receipt.bound {q : ℕ} {V Cst : Page} {O : Offers} {G : Mix.State → ℕ → ℚ}
    (R : Receipt q V O G) (M : Model q O G Cst) :
    ∀ j, j ≤ 11 → ∀ s, Supported q j s → ∀ r, r ≤ 48 → Cst j s r ≤ V j s r := by
  have key : ∀ m j, j + m = 11 → ∀ s, Supported q j s → ∀ r, r ≤ 48 → Cst j s r ≤ V j s r := by
    intro m
    induction m with
    | zero =>
      intro j hj s hs r hr
      have : j = 11 := by omega
      subst this
      exact (M.term s hs r hr).trans (R.last s hs r hr)
    | succ m ih =>
      intro j hj s hs r hr
      have hj' : j < 11 := by omega
      have h1 := M.recur j hj' s hs r hr
      have h3 := R.step j hj' s hs r hr
      have h2 : stepSum Cst (j+1) r (O.payment j s) (O.items j s) ≤
          stepSum V (j+1) r (O.payment j s) (O.items j s) :=
        stepSum_mono' (j+1) r _ _ (fun it hit => ((R.wt j hj' s hs it hit).1))
          (fun it hit p hp => (R.wt j hj' s hs it hit).2 p hp |>.2)
          (fun it hit p hp r' hr' => ih (j+1) (by omega) p.1 ((R.wt j hj' s hs it hit).2 p hp |>.1) r' hr')
      have h4 : (2:ℚ)^68 * Cst j s r ≤ 2^68 * V j s r := h1.trans (h2.trans h3)
      exact le_of_mul_le_mul_left h4 (by positivity)
  intro j hj
  exact key (11 - j) j (by omega)
#print axioms laneMix_mono'
#print axioms stepSum_mono'
#print axioms Receipt.bound
end
end Uniform2754.ChainDetailed.Product
