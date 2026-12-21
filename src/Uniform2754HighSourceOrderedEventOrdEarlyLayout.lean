import Uniform2754HighSourceOrderedEventOrdEarlyPriceDays
import Uniform2754HighSourceOrderedEventOrdEarlyPriceRows
import Uniform2754HighSourceOrderedEventOrdEarlyMasks
import Uniform2754HighSourceOrderedEventOrdEarlyCombine

/-! The local proof obligations for an encoded witness. The order of
the price tables and unit guards may differ from the elimination order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
local notation "normCost" => _root_.Uniform2754.EarlyReplay.normalized

structure Layout where
  days : Inputs
  nodes : List Row.Input
  tests : List Guard

def Layout.tables (x : Layout) (k : ℕ) :=
  (x.nodes.map (Row.Input.factor k) ++ x.days.factors) ++ x.tests.map (Guard.factor k)

variable {R : ℕ → Slice} {E : Field} {b : ℕ → ℚ} {r : Pin → ℝ} {W : Finset Pin}
  {l : List Arm} {u : Env} {k : ℕ} {B : Blocks R} {w : B.Witness}

structure Linked (B : Blocks R) (l : List Arm) (W : Finset Pin) (E : Field)
    (b : ℕ → ℚ) (r : Pin → ℝ) (k : ℕ) (x : Layout) (w : B.Witness) (u : Env) : Prop where
  daily : B.Priced b r w.1 w.2.2 k u x.days
  rows : List.Forall₂ (Row.Covers E w.1 k u) (Arm.forest R W l w.2.1) x.nodes
  tests : ∀ g ∈ x.tests, Table.read u (g.factor k) = k

theorem table_price {x : Layout} {a : Expr} (hk : 0 < k)
    (he : ∀ t y, 0 ≤ E t y) (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p)
    (hw : B.valid l W E b r w) (hp : normCost k u (x.tables k) ≤ normCost k u a.factors)
    (h : B.Linked l W E b r k x w u) :
    B.weight l E b r w * (k : ℝ) ^ (a.degree + 1) ≤ a.flat u := by
  apply Expr.factor_bound a k u hk _ _ (List.Perm.refl _)
  refine le_trans ?_ hp
  rw [Layout.tables,normalized_append,Guard.unit_of_read hk h.tests,mul_one,normalized_append]
  have hm := mem_product.mp hw.1
  have hc := (mul_ne_zero_iff.mp (show Choice.score w.1 (Arm.outcome R E w.1 l w.2.1) *
      B.cost b r w.1 w.2.2 ≠ 0 from hw.2)).1
  have hs := Row.score_bound hk he (mem_powerset.mp hm.1) (mem_product.mp hm.2).1 hc h.rows
  have hn : 0 ≤ normCost k u (x.nodes.map (Row.Input.factor k)) := by
    unfold _root_.Uniform2754.EarlyReplay.normalized
    exact List.prod_nonneg (by simp; intros; positivity)
  exact mul_le_mul hs (price_days hk hb hr h.daily) (B.cost_nn hb hr _ _) hn

#print axioms table_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
