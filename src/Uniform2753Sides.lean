import Uniform2753SidesGeo
import Uniform2752SidesFastDP1
import Uniform2752SidesFastDP2

/-! The `sides` premise of `SheetMass.jointResidual` for `g = 1 … 28`.

Powered by the zero-table flat-array DP (`Uniform2752SidesFastDP{,1,2}`), replacing all 28
`Uniform2753SidesG01..G28` table modules. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
noncomputable section
namespace SheetMass
open Arrival
namespace Sides

/-- Checked left rows (gap `g-1`). -/
def left (g : ℕ) : Trie := buildTrie (spec g (g - 1))

/-- Checked right rows (gap `g`). -/
def right (g : ℕ) : Trie := buildTrie (spec g g)

def sideL (g : ℕ) : ℤ → ℤ → ℚ := (spec g (g - 1)).A (left g)
def sideR (g : ℕ) : ℤ → ℤ → ℚ := (spec g g).A (right g)

def cost (g : ℕ) : ℚ := ∑ y ∈ possibleStarts g, productSide g (sideL g) (sideR g) y

theorem goodL (g : ℕ) (_hg : g ∈ Icc 1 28) : (spec g (g - 1)).Good (left g) :=
  buildTrie_good (spec g (g - 1)) (fun r _ _ => spec_a_le g (g - 1) r)

theorem goodR (g : ℕ) (_hg : g ∈ Icc 1 28) : (spec g g).Good (right g) :=
  buildTrie_good (spec g g) (fun r _ _ => spec_a_le g g r)

/-- The side pair for `g ∈ [1,28]`. -/
def pair (g : ℕ) (hg : g ∈ Icc 1 28) : SidePair g :=
  pairOf g (by simp only [mem_Icc] at hg; omega) (left g) (right g) (goodL g hg) (goodR g hg)

theorem pair_price (g : ℕ) (hg : g ∈ Icc 1 28) : (pair g hg).price = cost g := rfl

/-- The `sides` premise of `jointResidual` with `cost := Sides.cost`. -/
theorem sides : ∀ g ∈ Icc 1 28, ∃ s : SidePair g, cost g = s.price :=
  fun g hg => ⟨pair g hg, rfl⟩

theorem foldSum (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun s y => s + f y) 0 = ∑ y ∈ range n, f y := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp

theorem termEq (g : ℕ) (hg : 1 ≤ g) (hg2 : g ≤ 2048) (L R : Trie) (y : ℕ) (hy : y ≤ 2048 - g) :
    productSide g ((spec g (g - 1)).A L) ((spec g g).A R) y =
      (((spec g (g - 1)).val L y y * (spec g g).val R (2048 - g - y) (2048 - g - y) : ℕ) : ℚ) / 2 ^ (2 * K) := by
  unfold productSide
  have e1 : (spec g (g - 1)).A L (y : ℤ) ((y : ℤ) + g - 1) = ((spec g (g - 1)).val L y y : ℚ) / 2 ^ K := by
    unfold Spec.A
    split_ifs with h
    · have : y = 0 := by omega
      subst this; simp [Spec.val]
    · have hm : min y (((y : ℤ) + g - 1 - ((spec g (g - 1)).gap : ℕ)).toNat) = y := by
        rw [spec_gap]; omega
      simp only [Int.toNat_natCast, hm]
  have e2 : (spec g g).A R (2048 - (y : ℤ) - g) (2048 - (y : ℤ)) =
      ((spec g g).val R (2048 - g - y) (2048 - g - y) : ℚ) / 2 ^ K := by
    unfold Spec.A
    split_ifs with h
    · have : 2048 - g - y = 0 := by omega
      rw [this]; simp [Spec.val]
    · have ht : (2048 - (y : ℤ) - g).toNat = 2048 - g - y := by omega
      have hm : min (2048 - g - y) ((2048 - (y : ℤ) - ((spec g g).gap : ℕ)).toNat) = 2048 - g - y := by
        rw [spec_gap]; omega
      rw [ht, hm]
  rw [e1, e2]; push_cast; ring

theorem costFormula (g : ℕ) (hg : 1 ≤ g) (hg2 : g ≤ 2048) (L R : Trie) :
    ∑ y ∈ possibleStarts g, productSide g ((spec g (g - 1)).A L) ((spec g g).A R) y =
      (costNat g L R : ℚ) / 2 ^ (2 * K) := by
  have e : possibleStarts g = Ico ((0 : ℕ) : ℤ) ((2049 - g : ℕ) : ℤ) := by
    ext y; simp only [possibleStarts, mem_Icc, mem_Ico]; omega
  rw [e, Spec.castIco, Nat.Ico_zero_eq_range, costNat, foldSum, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun y hy => termEq g hg hg2 L R y (by simp only [mem_range] at hy; omega)

/-- Exact price numerators over `2^(2K)`. -/
abbrev costNum : ℕ → ℕ := fastCostNum

theorem cost_eq : ∀ g ∈ Icc 1 28, cost g = (costNum g : ℚ) / 2 ^ (2 * K) := by
  intro g hg
  simp only [mem_Icc] at hg
  obtain ⟨h1, h2⟩ := hg
  rw [cost, sideL, sideR, costFormula g h1 (by omega), left, right, costNat_eq_fastCostNat g h1]
  by_cases h14 : g ≤ 14
  · rw [fastCost_eq_1_14 g h1 h14]; rfl
  · rw [fastCost_eq_15_28 g (by omega) h2]; rfl

#print axioms sides
#print axioms cost_eq

end Sides
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
