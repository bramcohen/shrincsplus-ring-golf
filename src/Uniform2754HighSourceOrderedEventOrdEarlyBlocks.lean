import Uniform2754HighSourceOrderedEventOrdEarlyDaily
import Uniform2754HighSourceOrderedEventOrdEarlyDays
import Uniform2754HighSourceOrderedEventOrdEarlyPaths

/-! Simultaneously expand the boundary assignments on all retained dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

structure Blocks (R : ℕ → Slice) where
  n : ↥days → ℕ
  root : ↥days → Site
  sites : (i : ↥days) → Fin (n i + 1) → List Site
  mem : ∀ i, root i ∈ R i.val.val
  cover : ∀ i, (List.ofFn (sites i)).flatten = (walk (root i) 2049).map sh

namespace Blocks
variable {R : ℕ → Slice} (B : Blocks R) {b : ℕ → ℚ} {r : Pin → ℝ}

abbrev States := (i : ↥days) → Fin (B.n i) → Scan.State

def entry (b : ℕ → ℚ) (r : Pin → ℝ) (A : Finset Pin) (i : ↥days)
    (σ : Fin (B.n i) → Scan.State) : ℝ :=
  Scan.pathCost (Scan.product (matrix b r A i.val.val)) (B.n i) (B.sites i) σ 0 0

def cost (b : ℕ → ℚ) (r : Pin → ℝ) (A : Finset Pin) (σ : B.States) :=
  ∏ i, B.entry b r A i (σ i)

theorem cost_nn (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p) (A : Finset Pin) (σ : B.States) :
    0 ≤ B.cost b r A σ :=
  prod_nonneg fun _ _ => Scan.pathCost_nn _ (Scan.product_nn _ (matrix_nn hb hr)) _ _ _ _ _

theorem bound (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p) (A : Finset Pin) :
    localDays R b r A ≤ ∑ σ : B.States, B.cost b r A σ := by
  unfold cost localDays
  rw [← Fintype.prod_sum (B.entry b r A), ← prod_attach]
  refine prod_le_prod (fun i _ => sum_nonneg fun S _ => day_nonneg b r hb hr A _ S) ?_
  intro i _
  have h := daily_blocks hb hr (B.mem i) A _ (B.cover i)
  rw [Scan.expand] at h
  exact h

#print axioms bound
end Blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
