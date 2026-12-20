import Uniform2754HighSourceOrderedEventOrdTransferSeed
import Uniform2754HighSourceOrderedEventOrdTransferBridge
import Uniform2754HighSourceOrderedEventOrdPinMarks

/-! Every date can use the same weighted count inequality, including
the opening dates before any visible marks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestMass ForestJoint PinFlow

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
  (D : RequestChain RequestRow) (f : ℕ → Slice)

structure CountBounds : Prop where
  early : ∃ v, EarlyPrices D f v
  push : ∀ t, t ≤ 44 → ∀ x ∈ D.states t, f t = x.marks → RouteBounds R b P E D f t x
  last : ∀ x ∈ D.states 44, pureWord (f 45) ∈ D.states 45 →
    D.edge 44 x (pureWord (f 45)) *
      (∏ y ∈ f 45, E 44 y * PinFlow.marked b P 45 y) ≤ D.finish x (f 45)

theorem comparisons_of_counts (hb : ∀ t, 0 ≤ b t) (he : ∀ t y, 0 ≤ E t y)
    {N : ℕ} (h : ∀ Y ∈ middle R N 36, CountBounds R b (pinsOf 0 Y) E D (readDay Y)) :
    ∀ Y ∈ middle R N 36, Comparisons R b (pinsOf 0 Y) E D (readDay Y) := by
  intro Y hy
  have hc := h Y hy
  have hp : ∀ p ∈ pinsOf 0 Y, 10 ≤ p.1 := by
    rintro ⟨t,x⟩ hm
    exact ((PinFlow.Route.in_rectangle R t x).mp
      (PinFlow.Route.pins_in_rectangle R (Y := Y) hy hm)).1.1
  have hl (t : ℕ) (ht : t ≤ 44) (x : RequestRow) (hx : x ∈ D.states t)
      (hv : readDay Y t = x.marks) :=
    layer_of_routes R b (pinsOf 0 Y) E D (readDay Y) hb he t ht x
      (ForestCert.pin_day Y (t+1)) (hc.push t ht x hx hv)
  obtain ⟨v,hv⟩ := hc.early
  refine ⟨opening_of_prices R b _ E D _ hb he hp v hv ?_,fun t _ ht => hl t ht,hc.last⟩
  intro t ht x hx
  exact hl t (by omega) x (mem_filter.mp hx).1 (mem_filter.mp hx).2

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


structure CountCertificate where
  chain : RequestChain RequestRow
  visible : ∀ x, chain.visible x = x.marks
  prices : chain.Prices 34
  empty : chain.EmptyRoute 34
  fit : prices.bound ≤ 26/21
  counts : ∀ Y ∈ middle R 46 36, CountBounds R B (pinsOf 0 Y) e chain (readDay Y)

def CountCertificate.rows (D : CountCertificate large wide z w path) :
    RowCertificate large wide z w path := by
  have ha : ∀ s, 0 ≤ A s := fun _ => le_max_right _ _
  have hb : ∀ s, 0 ≤ B s := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x :=
    bearing_nonneg (rateOK large wide z) hb (table_nonneg (rateOK large wide z) ha hb 46)
  exact ⟨D.chain,D.visible,D.prices,D.empty,D.fit,
    comparisons_of_counts R B e D.chain hb he (N := 46) D.counts⟩

theorem joint_target_of_counts
    (cert : ∀ (l u f : Bool) (v : ℕ → Bool), v 9 = true →
      Nonempty (CountCertificate l u f v (Reflect.path v))) :
    JointTarget := by
  apply joint_target_of_rows
  intro l u f v hv
  obtain ⟨D⟩ := cert l u f v hv
  exact ⟨D.rows l u f v _⟩

#print axioms joint_target_of_counts
end ForestCert.WordDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
