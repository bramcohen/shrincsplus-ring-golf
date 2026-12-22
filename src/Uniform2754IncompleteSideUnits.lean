import Uniform2754IncompleteAreaWidth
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


def rateUnits (u : Spot) (i : ℕ) := (2:ℕ)^(11-min 11 (11+i-u.1))

def returnUnits (y : ℤ) (L h c : ℕ) (u : Spot) (a : ℕ) :=
  (∑ i ∈ range a, hitsAt y L u i * rateUnits u i) +
    (c - ∑ i ∈ range a, hitsAt y L u i) * (if a < h then rateUnits u a else 0)

theorem rateScale2048 (u : Spot) (i : ℕ) : layerRate u i * 2048 = (rateUnits u i : ℚ) := by
  let n := min 11 (11+i-u.1)
  have hn : n ≤ 11 := min_le_left _ _
  have e : (2048:ℚ) = 2^n * 2^(11-n) := by
    rw [←pow_add,Nat.add_sub_of_le hn]
    norm_num
  change 1 / (2:ℚ)^n * 2048 = ((2^(11-n) : ℕ) : ℚ)
  rw [e,←mul_assoc,div_mul_cancel₀ _ (by positivity),one_mul]
  norm_cast

theorem cutUpper (y : ℤ) (L h c : ℕ) (u : Spot) (a : ℕ) :
    cutPrice y L h c u a * 2048 ≤ (returnUnits y L h c u a : ℚ) := by
  have stop : stopRate u h a * 2048 = ((if a < h then rateUnits u a else 0 : ℕ) : ℚ) := by
    unfold stopRate
    split
    · exact rateScale2048 u a
    simp
  rw [cutPrice,returnUnits,add_mul,sum_mul,mul_assoc _ (stopRate u h a),stop,
    Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  · apply sum_le_sum
    intro i _
    rw [mul_assoc,rateScale2048,Nat.cast_mul]
  rw [←Nat.cast_sum]
  exact sub_le_iff_le_add.mpr (by
    rw [←Nat.cast_add]
    exact Nat.cast_le.mpr (by omega))

theorem returnUpper (t L c : ℕ) (y : ℤ) (u : Spot) (age : u.1 < 11)
    (b : ℕ → Spot → ℚ) (a : ℕ) (ha : a ≤ Secondary.height t L)
    (eq : b c u = stopRate u (Secondary.height t L) a) :
    Grouped.ceiling ⟨Secondary.height t L,L,y,[]⟩ b c u * 2048 ≤
      (returnUnits y L (Secondary.height t L) c u a : ℚ) := by
  rw [atCut t L c y u age b a ha eq]
  exact cutUpper ..

#print axioms returnUpper
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
