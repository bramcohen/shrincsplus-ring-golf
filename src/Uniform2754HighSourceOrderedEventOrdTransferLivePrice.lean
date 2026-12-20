import Uniform2754HighSourceOrderedEventOrdTransferLive
import Uniform2754HighSourceOrderedEventOrdTransferFit

/-! Restrict numerical comparisons to the live columns. Extending
prices by the forward mass preserves every factor and the final bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
attribute [local irreducible] reachable prefixMass

variable (path : ℕ → Site) (w : ℕ → Bool) (b : ℕ → ℚ) (E : ForestMass.Field)
local notation "R" => fullRoots path w
local notation "K" => (fun t => Finset.filter (liveAt path t) (reachable R t))

def livePrice (v : ℕ → RequestRow → ℝ) (t : ℕ) (x : RequestRow) :=
  if liveAt path t x then v t x else 0

structure LiveChecks where
  price : ℕ → RequestRow → ℝ
  factor : ℕ → ℝ
  closing : ℝ
  pos : ∀ t, 0 < factor t
  start : ∀ x ∈ K 10, prefixMass R b E 10 x ≤ price 10 x
  step : ∀ t, 10 ≤ t → t < 44 → ∀ y ∈ K (t+1),
    ColumnFit R b E t y (livePrice path price t) (factor t * price (t+1) y)
  last : ∑ x ∈ K 44, price 44 x * (∑ U, terminalCost R b E x U) ≤ closing
  fit : (∏ i ∈ range 34, factor (10+i)) * closing ≤ 26/21

theorem price_of_live (hp : ∀ t, path (t+1) = step (path t) (w t))
    (hb : ∀ t, 0 ≤ b t) (he : ∀ s i, 0 ≤ E s i) (C : LiveChecks path w b E) :
    ∃ π : (exactChain R b E hb he).Prices 34, π.bound ≤ 26/21 := by
  have h (t : ℕ) (ht : 10 ≤ t) (hu : t < 44) (y : RequestRow) (hy : y ∈ K (t+1)) :
      ∑ x ∈ K t, C.price t x * exactEdge R b E t x y ≤ C.factor t * C.price (t+1) y := by
    have h' := column_le R b E t y _ _ (C.step t ht hu y hy)
    simpa only [livePrice,ite_mul,zero_mul,← sum_filter] using h'
  let L : (exactChain R b E hb he).LivePrices (liveAt path) 34 :=
    ⟨C.price,C.factor,C.closing,C.pos,C.start,h,C.last⟩
  exact ⟨L.extend (path_closed path w b E hp hb he),C.fit⟩
end RequestForest

namespace ForestCert.WordDP
open ForestMass ForestJoint RequestForest
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S


def LiveInput := Nonempty (LiveChecks path w B e)

theorem price_of_checks (hp : ∀ t, path (t+1) = step (path t) (w t))
    (h : LiveInput large wide z w path) : PriceInput large wide z w path := by
  have ha : ∀ s, 0 ≤ A s := fun _ => le_max_right _ _
  have hb : ∀ s, 0 ≤ B s := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x :=
    bearing_nonneg (rateOK large wide z) hb (table_nonneg (rateOK large wide z) ha hb 46)
  obtain ⟨C⟩ := h
  exact price_of_live path w B e hp hb he C

theorem joint_target_of_live
    (h : ∀ (l u f : Bool) (v : ℕ → Bool), v 9 = true →
      LiveInput l u f v (Reflect.path v)) : JointTarget :=
  joint_target_of_prices fun l u f v hv => price_of_checks l u f v _ (Reflect.path_step v) (h l u f v hv)

#print axioms joint_target_of_live
end ForestCert.WordDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
