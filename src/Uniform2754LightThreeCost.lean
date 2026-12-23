import Uniform2754LightGroupMenu
import Uniform2754LightCostBridge
import Uniform2754LightDotSlices

/-! UNTESTED. At load three only two outgoing ages are charged and
only on the false branch. Each price is shared by all four tags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
noncomputable section
set_option maxHeartbeats 2400000

private theorem freeGroup (g : ℕ) (hg : 2 ≤ g) : groupPrice (Lcap g) = 0 := by
  rw [Lcap, if_neg (show g ≠ 0 by omega), if_neg (show g ≠ 1 by omega)]
  decide

def threeBill (u b : ℕ) (w : Window) (i j : Bool) (n s : ℕ) (t : Fin 4) :=
  _root_.Uniform2754.LightCost.sumTo (fun e => incomingWord u b 3 w (Reuse.lane 3 n e) *
    slicedWord 5 u b w.k e (n-e) s i j false t) (n+1)

def threeRow (u b : ℕ) (w : Window) (i j : Bool) (n s : ℕ) :=
  let f := threeBill u b w i j n s
  (f 0 + f 1 + f 2 + f 3) * (groupPrice (Lcap (min s 2)) * S^3)

theorem threeRow_eq (u b : ℕ) (w : Window) (i j : Bool) (n s : ℕ)
    (hw : domain 3 w) (hc : w.k+w.x+n ≤ 3) (hs : s ≤ w.k+n) :
    threeRow u b w i j n s =
      ∑ h : Bool, ∑ t : Fin 4,
        slicedBill 5 u b 3 w i j (incomingWord u b 3 w) n s h t *
        P 3 (groupMenu Lcap) h true
          (Paired.Duty.fullStep w 3 (w.k+n) s (if s=w.k+n then 0 else t.val)) := by
  have paid (h : Bool) (t : Fin 4) :
      P 3 (groupMenu Lcap) h true
        (Paired.Duty.fullStep w 3 (w.k+n) s (if s=w.k+n then 0 else t.val)) =
      groupPrice (Lcap (groupOf h s)) * S^3 :=
    groupMenu_price Lcap 3 h _ (closed hw (by omega : w.x+(w.k+n) ≤ 3) hs t)
  have off : groupPrice (Lcap (groupOf true s)) = 0 :=
    freeGroup _ (by simp [groupOf, Bool.toNat] <;> omega)
  have onTag : groupOf false s = min s 2 := by simp [groupOf, Bool.toNat]
  have hg (h : Bool) : groupPrice (Lcap (groupOf h s)) =
      if h then 0 else groupPrice (Lcap (min s 2)) := by
    cases h
    · simp [onTag]
    · simp [off]
  simp only [paid, hg, lightBoolSum, zero_mul, mul_zero, sum_const_zero, add_zero,
    lightFinFour, threeRow, threeBill, lightSumTo_eq, slicedBill, add_mul,
    Bool.false_eq_true, if_false, if_true, ↓reduceIte]

def threeCost (u b : ℕ) (w : Window) (i j : Bool) (n : ℕ) :=
  if w.k+w.x+n ≤ 3 then
    (den u b)^(3-n) * (16*radix b)^(3-(w.k+n)) *
      _root_.Uniform2754.LightCost.sumTo (threeRow u b w i j n) (min 2 (w.k+n+1))
  else 0

theorem threeCost_eq (u b : ℕ) (w : Window) (i j : Bool) (n : ℕ) (hw : domain 3 w) :
    threeCost u b w i j n =
      slicedCost 5 u b 3 w i j (incomingWord u b 3 w) (P 3 (groupMenu Lcap)) n := by
  unfold threeCost slicedCost
  split
  · rename_i hc
    rw [lightSumTo_eq]
    congr 1
    trans ∑ s ∈ range (w.k+n+1), threeRow u b w i j n s
    · refine sum_subset (range_mono (min_le_right _ _)) fun s hs h => ?_
      rw [mem_range] at hs h
      rw [threeRow, freeGroup (min s 2) (by omega), zero_mul, mul_zero]
    · exact sum_congr rfl fun s hs =>
        threeRow_eq u b w i j n s hw hc (Nat.le_of_lt_succ (mem_range.mp hs))
  · rfl

#print axioms threeCost_eq

def threeStageCheck (u : ℕ) (p : Menu) (w : Window) :=
  decide (∀ h : Bool,
    999 * _root_.Uniform2754.LightCost.sumTo (threeCost u 6 w h true) 4 ≤
    1000 * budget u 6 3 p h w)

theorem stage_six_three (u : ℕ) (p : Menu)
    (rows : ∀ k ≤ 3, windowSlice 3 k (threeStageCheck u p) = true) :
    Stage u 6 3 p (groupMenu Lcap) := by
  intro h w hw
  have check := windowSlice_sound rows w hw
  unfold threeStageCheck at check
  have bound := of_decide_eq_true check h
  rw [lightSumTo_eq] at bound
  have he : threeCost u 6 w h true = cost u 6 3 (groupMenu Lcap) h w :=
    funext fun n => threeCost_eq u 6 w h true n hw
  rw [he] at bound
  exact bound

#print axioms stage_six_three

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
