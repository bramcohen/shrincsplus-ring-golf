import Uniform2754IncompleteRateCeiling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

def stopRate (u : Spot) (h a : ℕ) := if a < h then layerRate u a else 0

def hitsAt (y : ℤ) (L : ℕ) (u : Spot) (i : ℕ) :=
  countHits (L*size i + 1) (intervalStart y u i) (size (11+i-u.1))

def cutPrice (y : ℤ) (L h c : ℕ) (u : Spot) (a : ℕ) :=
  (∑ i ∈ range a, (hitsAt y L u i : ℚ) * layerRate u i) +
    ((c:ℚ) - ∑ i ∈ range a, (hitsAt y L u i : ℚ)) * stopRate u h a

theorem rateAnti (u : Spot) : Antitone (layerRate u) := by
  intro i j le
  unfold layerRate
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega))

theorem stopNN (u : Spot) (h a : ℕ) : 0 ≤ stopRate u h a := by
  unfold stopRate layerRate
  split <;> positivity

theorem priceCut (y : ℤ) (L h c : ℕ) (u : Spot) (a : ℕ) (ha : a ≤ h) :
    priceAt y L h c u (stopRate u h a) = cutPrice y L h c u a := by
  let v := stopRate u h a
  let term := fun i => (hitsAt y L u i : ℚ) * max (layerRate u i - v) 0
  have drop : ∑ i ∈ range a, term i = ∑ i ∈ range h, term i := by
    apply sum_subset (range_mono ha)
    intro i hi out
    have le : layerRate u i ≤ v := by
      simp only [mem_range] at hi out
      dsimp only [v,stopRate]
      rw [if_pos (by omega)]
      exact rateAnti u (by omega)
    dsimp only [term]
    rw [max_eq_right (sub_nonpos.mpr le),mul_zero]
  have pay : ∑ i ∈ range a, term i =
      ∑ i ∈ range a, ((hitsAt y L u i : ℚ) * layerRate u i - (hitsAt y L u i : ℚ) * v) := by
    apply sum_congr rfl
    intro i hi
    have le : v ≤ layerRate u i := by
      dsimp only [v,stopRate]
      split
      · exact rateAnti u (mem_range.mp hi).le
      unfold layerRate
      positivity
    dsimp only [term]
    rw [max_eq_left (sub_nonneg.mpr le),mul_sub]
  change (c:ℚ) * v + ∑ i ∈ range h, term i = _
  rw [←drop,pay,sum_sub_distrib,←sum_mul,cutPrice]
  unfold v
  ring

#print axioms priceCut
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
