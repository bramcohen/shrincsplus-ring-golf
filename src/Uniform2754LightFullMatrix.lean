import Uniform2754LightStageSlices

/-! UNTESTED. When all feasible arrivals fit in the matrix, use the
full stage budget directly. No tail estimate or half-budget split is
needed on those windows, even at large loads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
open _root_.Uniform2754.LightSlotGrid
noncomputable section
set_option maxHeartbeats 2400000

def fullMatrixCheck (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (w : Window) : Bool :=
  decide (∀ h : Bool,
    999 * ((den u b / 4096)^q * (∑ n ∈ range (q-w.k-w.x+1), ∑ e ∈ range (n+1),
      matrixCharge q next digit w h n e * coeff w n e)) ≤
        2^32 * S^(w.x+w.y) * (1000 * budget u b q p h w))

theorem stage_fullMatrix (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (mat : MatrixSource u b q next digit) (prof : ProfileSource u b q coeff)
    (h : Bool) (w : Window) (hw : domain q w) (small : q-w.k-w.x ≤ 8)
    (check : fullMatrixCheck u b q p next digit coeff w = true) :
    999 * (∑ n ∈ range (q+1), cost u b q next h w n) ≤ 1000 * budget u b q p h w := by
  have trim : (∑ n ∈ range (q-w.k-w.x+1), cost u b q next h w n) =
      ∑ n ∈ range (q+1), cost u b q next h w n := by
    refine sum_subset (range_mono (by omega)) fun n _ hn => ?_
    rw [mem_range] at hn
    rw [cost, slicedCost, if_neg (show ¬ w.k+w.x+n ≤ q by omega)]
  rw [← trim]
  have hc := groups_le w u b q hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  have bound := kept_packed_cost q (q-w.k-w.x) u b (S^(w.x+w.y)) w h (P q next)
    (coeff w) (matrixCharge q next digit w h) (by omega) hd hc
    (fun n hn ok e he => by
      rw [← arrival_eq]
      exact prof w hw n (hn.trans small) ok e he)
    (fun n hn ok e he => matrix_weight u b q next digit mat w h n e (hn.trans small) ok he)
  have hs : 0 < S := by unfold S; positivity
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^32 * S^(w.x+w.y))
  rw [Nat.mul_left_comm _ 999]
  unfold fullMatrixCheck at check
  exact (Nat.mul_le_mul_left 999 bound).trans (of_decide_eq_true check h)

#print axioms stage_fullMatrix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
