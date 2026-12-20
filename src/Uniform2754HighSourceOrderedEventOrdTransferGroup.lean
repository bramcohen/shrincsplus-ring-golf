import Uniform2754HighSourceOrderedEventOrdTransferBands
import Uniform2754HighSourceOrderedEventOrdTransferLift

/-! Bound the incoming price from all rows of one fixed site type.
The pattern family may use every legal pair of sending edges. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

local instance : DecidableEq RequestRow := Classical.typeDecidableEq _
local instance : DecidableEq (Site → ℕ) := Classical.typeDecidableEq _

variable (R : ℕ → Slice) (P : Finset Pin) (t : ℕ)
  (y : RequestRow) (X : Finset RequestRow) (d : Site → Supply)
  (M : Site → ℕ) (Z : Finset (Pattern Site)) (p : Site → ℝ)
local notation "N" => (fun i => demand y (childMap false i))

def routePrice (a : RequestRow → ℝ) :=
  ∑ x ∈ X, a x * (copies (routes R P t x) y : ℝ)

def patternsCost (e q l r : Site → ℝ) :=
  ∑ z ∈ Z, ∏ i, baseCost (d i) (p i) (z.1 i) (z.2 (neighbour i)) *
    letterCost (e i) (q i) (l i) (r i) (z.1 i) (z.2 i) (N i)

theorem group_count (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ y.marks)
    (hx : ∀ x ∈ X, Separated (R t) x)
    (hd : ∀ x ∈ X, supplyOf (R t) x = d)
    (hm : ∀ x ∈ X, ∀ i, x.hidden i ≤ M i)
    (hz : ∀ z, legalPattern R P t z → z ∈ Z)
    (hp : ∀ i, 0 ≤ p i)
    (a : RequestRow → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (ha : ∀ x ∈ X, a x ≤ w * ∏ i, p i ^ beyond x i) :
    routePrice R P t y X a ≤ w *
      ∑ m ∈ Fintype.piFinset (fun i => indices (d i) (M i)),
        (∏ i, p i ^ m i) * (∑ z ∈ Z, (countAt neighbour d N m z : ℝ)) := by
  let S := Fintype.piFinset (fun i => indices (d i) (M i))
  let f := fun m : Site → ℕ =>
    (∏ i, p i ^ m i) * (∑ z ∈ Z, (countAt neighbour d N m z : ℝ))
  have sub : X.image beyond ⊆ S := by
    intro m hm'
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hm'
    dsimp only [S]
    rw [← hd x hx']
    exact beyond_mem (hx x hx') M (hm x hx')
  have inj : Set.InjOn beyond X := by
    intro x hx' x' hx'' e
    exact beyond_inj (hx x hx') (hx x' hx'') ((hd x hx').trans (hd x' hx'').symm) e
  have nn (m : Site → ℕ) : 0 ≤ ∏ i, p i ^ m i :=
    prod_nonneg fun i _ => pow_nonneg (hp i) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (f := f) sub (fun m _ _ => mul_nonneg (nn _) (sum_nonneg fun _ _ => Nat.cast_nonneg _))) hw)
  rw [sum_image inj,mul_sum]
  apply sum_le_sum
  intro x hmem
  have hb := row_matches (hx x hmem)
  rw [hd x hmem] at hb
  have hc := routes_le_patterns R P t x y hs d (beyond x) Z hb hz
  dsimp only [f]
  rw [← mul_assoc]
  exact mul_le_mul (ha x hmem) (by exact_mod_cast hc) (Nat.cast_nonneg _) (mul_nonneg hw (nn _))

theorem group_compressed (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ y.marks)
    (hx : ∀ x ∈ X, Separated (R t) x)
    (hd : ∀ x ∈ X, supplyOf (R t) x = d)
    (hm : ∀ x ∈ X, ∀ i, x.hidden i ≤ M i)
    (hz : ∀ z, legalPattern R P t z → z ∈ Z)
    (hp : ∀ i, 0 ≤ p i)
    (a : RequestRow → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (ha : ∀ x ∈ X, a x ≤ w * ∏ i, p i ^ beyond x i)
    (e q l r : Site → ℝ) (he : ∀ i, 0 ≤ e i)
    (h : ∀ z ∈ Z, ∀ i, Radii (d i) (p i) (l i) (r (neighbour i))
      (z.1 i) (z.2 (neighbour i)))
    (hq : ∀ i, 2 ≤ N i → 0 < q i ∧ e i*(l i+r i) ≤ q i) :
    (∏ i, e i ^ (N i-1)) * routePrice R P t y X a ≤
      w * ((∏ i, q i ^ (N i-1)) * patternsCost y d Z p e q l r) := by
  have hc := group_count R P t y X d M Z p hs hx hd hm hz hp a w hw ha
  refine (mul_le_mul_of_nonneg_left hc
    (prod_nonneg fun i _ => pow_nonneg (he i) (N i-1))).trans ?_
  rw [mul_left_comm _ w]
  exact mul_le_mul_of_nonneg_left
    (compress_patterns neighbour d M N p e q l r Z hp he h hq) hw

#print axioms group_compressed
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
