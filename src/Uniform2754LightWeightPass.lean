import Uniform2754LightWeightTile
import Uniform2754LightArrivalSlices

/-! UNTESTED. The left lookup forgets the first tag. The right lookup forgets the last
count and tag. No outgoing age or hit loop remains in the final pass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedPass (u b q : ℕ) (T W : WeightTable) (w : Window) :=
  _root_.Uniform2754.LightCost.sumTo (fun n =>
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
      _root_.Uniform2754.LightCost.sumTo (fun e =>
        let a := T (firstZero w) n e
        if a = 0 then 0 else a * W (weightKey q n w) n e) (n+1)) (q-w.k-w.x+1)

theorem pairedPass_table {u b q : ℕ} {p : Menu} {i j : Bool} {T W : WeightTable}
    (w : Window) (hw : domain q w)
    (live : ∀ n ≤ q-w.k-w.x, ∀ e ≤ n, T (firstZero w) n e ≠ 0 →
      W (weightKey q n w) n e = laneWeight u b q p i j w n e) :
    pairedPass u b q T W w = tablePass u b q p i j w (T (firstZero w)) := by
  rw [pairedPass, tablePass, lightSumTo_eq, lightSumTo_eq]
  refine sum_congr rfl fun n hn => ?_
  have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
  have size : w.k+w.x+w.y+w.z ≤ q := hw.1
  rw [sparseCost_eq, costN_by_e, if_pos (show w.k+w.x+n ≤ q by omega)]
  apply congrArg (fun v : ℕ => (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * v)
  rw [lightSumTo_eq, lightSumTo_eq]
  refine sum_congr rfl fun e he => ?_
  have he' := Nat.le_of_lt_succ (mem_range.mp he)
  change (if T (firstZero w) n e = 0 then 0 else
    T (firstZero w) n e * W (weightKey q n w) n e) =
      T (firstZero w) n ((e+(q+1)*(n-e))%(q+1)) * laneWeight u b q p i j w n e
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show e < q+1 by omega)]
  split
  · rename_i z
    rw [z, zero_mul]
  · rename_i nz
    rw [live n hn' e he' nz]

theorem pairedPass_of_live {u b q : ℕ} {p : Menu} {i j : Bool} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (w : Window) (hw : domain q w)
    (live : ∀ n ≤ q-w.k-w.x, ∀ e ≤ n, T (firstZero w) n e ≠ 0 →
      W (weightKey q n w) n e = laneWeight u b q p i j w n e) :
    pairedPass u b q T W w = sparsePass u b q p i j w := by
  rw [← tablePass_of_slices u b q T arr p i j w hw]
  exact pairedPass_table w hw live

#print axioms pairedPass_table

theorem pairedPass_eq {u b q : ℕ} {p : Menu} {i j : Bool} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (weights : WeightValid u b q p i j W) (w : Window) (hw : domain q w) :
    pairedPass u b q T W w = sparsePass u b q p i j w := by
  exact pairedPass_of_live arr w hw (fun n hn e he _ => weights.read w hw n e hn he)

#print axioms pairedPass_of_live
#print axioms pairedPass_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
