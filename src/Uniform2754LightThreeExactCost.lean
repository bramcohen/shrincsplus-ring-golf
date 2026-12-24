import Uniform2754LightThreeExactTag
import Uniform2754LightThreeCost

/-! UNTESTED. Only reachable successors enter the cost sum. Their fitted
prices agree exactly with the two-group terminal calculation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

theorem three_price_eq (p : Menu) (neutral : ∀ g, ∀ j < 4, p g j = S)
    (h : Bool) (w : Window) (hw : domain 3 w) :
    P 3 (fit 3 (4000 * 2^144) p (fun b v => Lthree b v * H 3)) h true w =
      P 3 (groupMenu Lcap) h true w := by
  let F := fit 3 (4000 * 2^144) p (fun b v => Lthree b v * H 3)
  let g := groupOf h w.k
  have entry : F g (4 + 16*w.tx + 4*w.ty + w.tz) =
      groupMenu Lcap g (4 + 16*w.tx + 4*w.ty + w.tz) := by
    rw [groupMenu, if_neg (by omega)]
    exact three_tag_eq p neutral h w hw
  have low (j : ℕ) (hj : j < 4) : F g j = groupMenu Lcap g j := by
    simp only [F, fit, groupMenu, if_pos hj, neutral g j hj]
  change P 3 F h true w = _
  simp only [g] at entry low
  simp only [P, entry, low 0 (by decide), low 1 (by decide), low 2 (by decide), low 3 (by decide)]

theorem three_cost_eq (p : Menu) (neutral : ∀ g, ∀ j < 4, p g j = S)
    (u b : ℕ) (w : Window) (i j : Bool) (n : ℕ) (hw : domain 3 w) :
    slicedCost 5 u b 3 w i j (incomingWord u b 3 w)
      (P 3 (fit 3 (4000 * 2^144) p (fun a v => Lthree a v * H 3))) n =
        threeCost u b w i j n := by
  rw [threeCost_eq u b w i j n hw]
  unfold slicedCost
  split
  · rename_i hc
    refine congrArg (fun z : ℕ => (den u b)^(3-n) * (16*radix b)^(3-(w.k+n)) * z) ?_
    refine sum_congr rfl fun s hs => sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
    have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
    rw [three_price_eq p neutral a _ (closed hw (by omega : w.x+(w.k+n) ≤ 3) hs' t)]
  · rfl

#print axioms three_cost_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
