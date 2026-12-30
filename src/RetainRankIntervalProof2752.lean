import RetainRankSupport2752
import RetainRankInterval2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.RankSupport2752
open RetainRankAxes2752
open Alias29.PairLite
open Paths Contacts Paired _root_.Alias29.CDF
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem sumLaw (b : ℕ) : SumLaw b (Paths.sumAt b) := by
  intro x y z w hx hy hz hw h
  let t : Projected := ![⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩]
  obtain ⟨a,ha⟩ := RankSupport2752.source b t h
  have digit (i : Fin 4) :
      RetainRankAxes2752.low (cap b) (t i).val ≤ vec b a i ∧ vec b a i ≤ RetainRankAxes2752.high (cap b) (t i).val := by
    have hi : vec b a i ≤ cap b := Paths.bounded b a _
    rcases ha i with he | he <;> rw [he] <;> unfold RetainRankAxes2752.low RetainRankAxes2752.high <;> split <;> omega
  have h0 : RetainRankAxes2752.low (cap b) x ≤ vec b a 0 ∧ vec b a 0 ≤ RetainRankAxes2752.high (cap b) x := digit 0
  have h1 : RetainRankAxes2752.low (cap b) y ≤ vec b a 1 ∧ vec b a 1 ≤ RetainRankAxes2752.high (cap b) y := digit 1
  have h2 : RetainRankAxes2752.low (cap b) z ≤ vec b a 2 ∧ vec b a 2 ≤ RetainRankAxes2752.high (cap b) z := digit 2
  have h3 : RetainRankAxes2752.low (cap b) w ≤ vec b a 3 ∧ vec b a 3 ≤ RetainRankAxes2752.high (cap b) w := digit 3
  have hs := RankSupport2752.sameSum b a
  simp only [RetainRankAxes2752.bounds, show _root_.Alias29.FastRows.cap b = cap b by rfl]
  omega

theorem intervalExact (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Alias29.PairLite.Mask) :
    intervalRank (Paths.sumAt b) u b k n v R m d = calcSum u b k n v R m d := by
  rw [intervalRank_eq _ _ _ _ _ _ _ _ _ (sumLaw b), exactRank]

end Short2755.Primary.RootGame.Alias29.Reentry.RankSupport2752
