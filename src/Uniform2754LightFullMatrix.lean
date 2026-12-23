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

/-- Use the tail tables only where the full arrival count exceeds eight. -/
def adaptiveWindow (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ) (w : Window) : Bool :=
  if q-w.k-w.x ≤ 8 then
    fullMatrixCheck u b q p next digit (fun v => coeff (profileRep v)) w
  else stageWindowCheck u b q p next digit coeff cut w

theorem stage_adaptive (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ) (hd : 4096 ∣ den u b)
    (matrix : ∀ k ≤ q, matrixSlice u b q next digit k = true)
    (profiles : ∀ k ≤ q, profileBatch u b q (fun w => coeff (profileRep w)) k = true)
    (windows : ∀ k ≤ q, windowSlice q k (adaptiveWindow u b q p next digit coeff cut) = true) :
    Stage u b q p next := by
  have mat := matrix_of_slices u b q next digit matrix
  have prof := profile_of_batches u b q (fun w => coeff (profileRep w))
    (fun _ _ => rfl) profiles
  intro h w hw
  have ok := windowSlice_sound windows w hw
  unfold adaptiveWindow at ok
  by_cases small : q-w.k-w.x ≤ 8
  · rw [if_pos small] at ok
    exact stage_fullMatrix u b q p next digit _ hd mat prof h w hw small ok
  · rw [if_neg small] at ok
    unfold stageWindowCheck at ok
    have bounds := of_decide_eq_true ok h
    have hc : min (cut w) (min 8 q) ≤ min 8 q := min_le_right _ _
    refine stage_window_at u b q _ hc p next h w hw hd (tailPeak u b q next h w) ?_
      (kept_of_matrix_at u b q _ hc p next digit _ hd mat prof h w hw bounds.1) bounds.2
    intro n _ _ e he i _
    unfold tailPeak
    exact Finset.le_sup (f := fun j => tailPart u b q next h w n j i)
      (mem_range.mpr (Nat.lt_succ_of_le he))

#print axioms stage_adaptive

/-- Apply the powers once per group across all hits and splits of n. -/
def factoredRow (q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (w : Window) (h : Bool) (coeff : ℕ → ℕ → ℕ) (n : ℕ) :=
  let r := min w.y (q-w.x-(w.k+n))
  let t := if r = 0 then 0 else w.ty
  _root_.Uniform2754.LightCost.sumTo (fun g =>
    (next g 2 ^ w.x * next g 3 ^ r * S^(w.y-r)) *
      _root_.Uniform2754.LightCost.sumTo (fun e => coeff n e *
        _root_.Uniform2754.LightCost.sumTo (fun d => next g (4+16*d+4*w.tx+t) *
          digit (((2*w.k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e)) 4) (n+1)) 6

theorem factoredRow_eq (q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (w : Window) (h : Bool) (coeff : ℕ → ℕ → ℕ) (n : ℕ) :
    factoredRow q next digit w h coeff n =
      ∑ e ∈ range (n+1), matrixCharge q next digit w h n e * coeff n e := by
  simp only [factoredRow, lightSumTo_eq, matrixCharge, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => sum_congr rfl fun d _ => ?_
  simp only [rowMenu, slotMenuRow]
  ac_rfl

def matrixTotal (q cut : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (w : Window) (h : Bool) (coeff : ℕ → ℕ → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (factoredRow q next digit w h coeff) (cut+1)

theorem matrixTotal_eq (q cut : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (w : Window) (h : Bool) (coeff : ℕ → ℕ → ℕ) :
    matrixTotal q cut next digit w h coeff =
      ∑ n ∈ range (cut+1), ∑ e ∈ range (n+1), matrixCharge q next digit w h n e * coeff n e := by
  rw [matrixTotal, lightSumTo_eq]
  exact sum_congr rfl fun n _ => factoredRow_eq q next digit w h coeff n

#print axioms matrixTotal_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
