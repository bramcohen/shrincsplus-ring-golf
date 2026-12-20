import Uniform2754HighSourceOrderedEventOrdTransferGroup
import Uniform2754HighSourceOrderedEventOrdTransferConcrete

/-! For an exact-chain column, sum the compressed bounds over
parent site types. No enumeration of hidden counts remains. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
attribute [local irreducible] reachable
local instance : DecidableEq Supply := Classical.typeDecidableEq _
local instance : DecidableEq (Site → Supply) := Classical.typeDecidableEq _

def shapePins (s : Slice) (d : Site → Supply) (t : ℕ) (y : RequestRow) : Finset Pin :=
  pinSet t (univ.filter fun i => i ∉ s ∧ d i = .single) ∪ pinSet (t+1) y.marks

theorem shape_eq {s : Slice} {x : RequestRow} (hx : Separated s x) (t : ℕ) (y : RequestRow) :
    shapePins s (supplyOf s x) t y = twoDays t x y := by
  have h : (univ.filter fun i => i ∉ s ∧ supplyOf s x i = .single) = x.marks := by
    ext i
    simp only [mem_filter,mem_univ,true_and,← mark_iff hx]
  rw [shapePins,h,twoDays]

variable (R : ℕ → Slice) (b : ℕ → ℚ) (E : ForestMass.Field) (t : ℕ)
  (y : RequestRow) (v : RequestRow → ℝ)
  (p e q l r : Site → ℝ)
  (w : (Site → Supply) → ℝ) (Z : (Site → Supply) → Finset (Pattern Site))
local notation "N" => (fun i => demand y (childMap false i))
local notation "D" => supplyOf (R t)
local notation "X" => reachable R t
local notation "Y" => Finset.image D X

structure ColumnChecks : Prop where
  parent : ∀ i, 0 ≤ p i
  child : ∀ i, 0 ≤ e i
  scale : ∀ i, 2 ≤ N i → 0 < q i ∧ e i*(l i+r i) ≤ q i
  nn : ∀ d ∈ Y, 0 ≤ w d
  retain : ∀ d ∈ Y, ∀ z, legalPattern R (shapePins (R t) d t y) t z → z ∈ Z d
  radii : ∀ d ∈ Y, ∀ z ∈ Z d, ∀ i, Radii (d i) (p i) (l i) (r (neighbour i))
    (z.1 i) (z.2 (neighbour i))
  price : ∀ x ∈ X, v x * localWeight b (twoDays t x y) E t x ≤
    w (D x) * ∏ i, p i ^ beyond x i

theorem compress_column (h : ColumnChecks R b E t y v p e q l r w Z) :
    (∏ i, e i ^ (N i-1)) * (∑ x ∈ X, v x * exactEdge R b E t x y) ≤
    (∏ i, q i ^ (N i-1)) * ∑ d ∈ Y, w d * patternsCost y d (Z d) p e q l r := by
  have hm : ∀ x ∈ X, D x ∈ Y := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm (fun x => v x * exactEdge R b E t x y),mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  let F := Finset.filter (fun x => D x = d) X
  let P := shapePins (R t) d t y
  let a := fun x => v x * localWeight b P E t x
  have eq (x : RequestRow) (hx : x ∈ F) : P = twoDays t x y := by
    unfold P
    rw [← (mem_filter.mp hx).2]
    exact shape_eq (reachable_properties R t (mem_filter.mp hx).1).1 t y
  have hprice (x : RequestRow) (hx : x ∈ F) : a x ≤ w d * ∏ i, p i ^ beyond x i := by
    unfold a
    rw [eq x hx,← (mem_filter.mp hx).2]
    exact h.price x (mem_filter.mp hx).1
  have hsum : ∑ x ∈ F, v x * exactEdge R b E t x y = routePrice R P t y F a := by
    apply sum_congr rfl
    intro x hx
    rw [exactEdge,← eq x hx,← mul_assoc]
  have hs (c : Site) : (t+1,c) ∈ P ↔ c ∈ y.marks := by
    simp [P,shapePins,pinSet]
  let M := fun i => F.sup fun x => x.hidden i
  rw [hsum,mul_left_comm _ (w d)]
  exact group_compressed R P t y F d M (Z d) p hs
    (fun x hx => (reachable_properties R t (mem_filter.mp hx).1).1)
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx i => le_sup (f := fun x => x.hidden i) hx)
    (h.retain d hd) h.parent a (w d) (h.nn d hd) hprice e q l r h.child
    (h.radii d hd) h.scale

#print axioms compress_column
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! Convert compressed column comparisons into the price inequalities
on the reachable chain. The first and joint closing comparisons are
kept separate from the ordinary transitions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
attribute [local irreducible] reachable prefixMass
local instance : DecidableEq (Site → Supply) := Classical.typeDecidableEq _

variable (R : ℕ → Slice) (b : ℕ → ℚ) (E : ForestMass.Field)
  (t : ℕ) (y : RequestRow) (v : RequestRow → ℝ) (cap : ℝ)
local notation "N" => (fun i => demand y (childMap false i))
local notation "Y" => Finset.image (supplyOf (R t)) (reachable R t)

def ColumnFit : Prop :=
  ∃ (p e q l r : Site → ℝ) (w : (Site → Supply) → ℝ)
    (Z : (Site → Supply) → Finset (Pattern Site)),
    ColumnChecks R b E t y v p e q l r w Z ∧
    0 < (∏ i, e i ^ (N i-1)) ∧
    (∏ i, q i ^ (N i-1)) * (∑ d ∈ Y, w d * patternsCost y d (Z d) p e q l r) ≤
      (∏ i, e i ^ (N i-1)) * cap

theorem column_le (h : ColumnFit R b E t y v cap) :
    ∑ x ∈ reachable R t, v x * exactEdge R b E t x y ≤ cap := by
  obtain ⟨p,e,q,l,r,w,Z,hc,hp,hle⟩ := h
  exact le_of_mul_le_mul_left ((compress_column R b E t y v p e q l r w Z hc).trans hle) hp

structure CompressedPrices where
  price : ℕ → RequestRow → ℝ
  factor : ℕ → ℝ
  closing : ℝ
  nonneg : ∀ t, 0 ≤ factor t
  start : ∀ x ∈ reachable R 10, prefixMass R b E 10 x ≤ price 10 x
  step : ∀ t, 10 ≤ t → t < 44 → ∀ y ∈ reachable R (t+1),
    ColumnFit R b E t y (price t) (factor t * price (t+1) y)
  last : ∑ x ∈ reachable R 44, price 44 x * (∑ U, terminalCost R b E x U) ≤ closing
  fit : (∏ i ∈ range 34, factor (10+i)) * closing ≤ 26/21

theorem price_of_compressed (hb : ∀ t, 0 ≤ b t) (he : ∀ s i, 0 ≤ E s i)
    (C : CompressedPrices R b E) :
    ∃ π : (exactChain R b E hb he).Prices 34, π.bound ≤ 26/21 := by
  refine ⟨⟨C.price,C.factor,C.closing,C.nonneg,C.start,?_,C.last⟩,C.fit⟩
  intro t ht hu y hy
  exact column_le R b E t y (C.price t) _ (C.step t ht hu y hy)

#print axioms price_of_compressed
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
