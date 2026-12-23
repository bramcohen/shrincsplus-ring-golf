import Uniform2754LightMenuChain

/-! UNTESTED. The local choice of the least tag prices also minimizes
every preceding stage. Any feasible stored chain with those bases can
therefore be used to bound the fitted prices without reducing them. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000

namespace FitMenu

theorem price_mono {p r : Menu} (le : ∀ g j, p g j ≤ r g j)
    (q : ℕ) (h z : Bool) (w : Window) : P q p h z w ≤ P q r h z w := by
  simp only [P]
  refine Nat.mul_le_mul_right _ ?_
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (le _ _) _)
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (le _ _) _)
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (le _ _) _)
  exact Nat.mul_le_mul (le _ _) (Nat.pow_le_pow_left (le _ _) _)

theorem slice_mono {p r : Menu} (le : ∀ g j, p g j ≤ r g j)
    (u b q : ℕ) (w : Window) (i j : Bool) (n : ℕ) :
    slicedCost 5 u b q w i j (incomingWord u b q w) (P q p) n ≤
    slicedCost 5 u b q w i j (incomingWord u b q w) (P q r) n := by
  unfold slicedCost
  split
  · refine Nat.mul_le_mul_left _ (sum_le_sum fun s _ =>
      sum_le_sum fun h _ => sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_)
    exact price_mono le _ _ _ _
  · exact le_rfl

theorem chain_le (i : Fin 3) (q : ℕ) (base r : ℕ → Menu) (L : Bool → Window → ℕ)
    (pos : ∀ m ≤ 6, Positive (base m))
    (same : ∀ m ≤ 6, ∀ g, ∀ j < 4, r m g j = base m g j)
    (last : TerminalPrice q (r 0) L)
    (steps : ∀ m < 6, Stage (Event.width i) (7-(m+1)) q (r (m+1)) (r m)) :
    ∀ m ≤ 6, ∀ g j, chain (Event.width i) q base L m g j ≤ r m g j := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [chain]
    exact fit_le (fun h w => L h w * H q) (pos 0 hm) (by decide : 0 < 4000 * 2^144)
      (r 0) (same 0 hm) last
  | succ m ih =>
    intro hm
    have prev := ih (by omega)
    let b := 7-(m+1)
    have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
    have positive : 0 < 1000 * advanceUnit (Event.width i) b q 1 := by
      have hd := (Paired.validUnit hu (show b < 11 by unfold b; omega)).1
      have hr : 0 < radix b := by unfold radix; split_ifs <;> decide
      unfold advanceUnit Paired.Duty.Numeric.scale
      positivity
    rw [chain]
    refine fit_le (fun j v => 999 * ∑ n ∈ range (q+1), cost (Event.width i) b q
      (chain (Event.width i) q base L m) j v n) (pos (m+1) hm) positive (r (m+1)) (same (m+1) hm) ?_
    intro h w hw
    have paid := steps m hm h w hw
    rw [budget, ← mul_assoc] at paid
    exact le_trans (Nat.mul_le_mul_left 999 (sum_le_sum fun n _ =>
      slice_mono prev (Event.width i) b q w h true n)) paid

#print axioms chain_le
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
