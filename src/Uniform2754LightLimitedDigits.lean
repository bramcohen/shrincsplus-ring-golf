import Uniform2754LightPriceDigitsBridge
import Uniform2754LightMarkedWeights
import Uniform2754LightWeightRoot

/-! UNTESTED. Ticket windows keep two binary labels. Root windows allow four first labels but only a zero second label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def PriceRange (q : ℕ) (p : Menu) (K : LaneTable) (W : WeightTable) (A C : ℕ → ℕ) : Prop :=
  ∀ k ≤ q, ∀ x ≤ q-k, ∀ n ≤ q-k-x, ∀ y ≤ q-k-x-n,
    _root_.Uniform2754.LightPriceDigits.limited q k x n y p (K k n)
      (fun a c e => W ⟨k,x,y,0,a,c,0⟩ n e) (A x) (C y) = true

theorem KernelValid.marked_digits {u b q : ℕ} {p : Menu} {K : LaneTable} {W : WeightTable}
    (ok : KernelValid u b q p false false K)
    (prices : PriceRange q p K W (fun x => min 2 (tagRangeSize x)) (fun y => min 2 (tagRangeSize y))) :
    MarkedWeights u b q p W := by
  intro k hk x hx n hn
  simp only [markedWeightTile, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro y hy a ha c hc e he
  have bound : y ≤ q-k-x-n := by omega
  have eq := prices k hk x hx n hn y bound
  simp only [_root_.Uniform2754.LightPriceDigits.limited, List.all_eq_true, List.mem_range, beq_iff_eq] at eq
  exact (eq a ha c hc e he).trans ((price_eq_kernel q k x n y p K a c e bound
    (lt_of_lt_of_le hc (min_le_right _ _))).trans
      (ok.read ⟨k,x,y,0,a,c,0⟩ n e hk (show n ≤ q-k by omega) (by omega)))

theorem KernelValid.root_digits {u b q : ℕ} {p : Menu} {K : LaneTable} {W : WeightTable} {i j : Bool}
    (ok : KernelValid u b q p i j K) (prices : PriceRange q p K W tagRangeSize (fun _ => 1)) :
    WeightRoot u b q p i j W := by
  intro k hk x hx n hn
  simp only [weightRootTile, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro y hy a ha e he
  have bound : y ≤ q-k-x-n := by omega
  have eq := prices k hk x hx n hn y bound
  simp only [_root_.Uniform2754.LightPriceDigits.limited, List.all_eq_true, List.mem_range, beq_iff_eq] at eq
  have hc : 0 < tagRangeSize y := by unfold tagRangeSize; split <;> decide
  exact (eq a ha 0 (by decide) e he).trans ((price_eq_kernel q k x n y p K a 0 e bound hc).trans
    (ok.read ⟨k,x,y,0,a,0,0⟩ n e hk (show n ≤ q-k by omega) (by omega)))

#print axioms KernelValid.marked_digits
#print axioms KernelValid.root_digits
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
