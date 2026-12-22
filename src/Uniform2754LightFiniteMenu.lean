import Uniform2754LightMenuChain

/-! UNTESTED. The fitted menu can differ outside the six groups read by
the price kernel. Comparing the 24 stored factors per stage suffices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000

namespace FitMenu

private theorem group_bound (h : Bool) (k : ℕ) : groupOf h k < 6 := by
  cases h <;> simp [groupOf] <;> omega

theorem fit_price_eq (q D : ℕ) (p r : Menu) (f : Bool → Window → ℕ)
    (same : ∀ g < 6, ∀ j < 4, p g j = r g j) :
    P q (fit q D p f) = P q (fit q D r f) := by
  have needs : need q D p f = need q D r f := by
    funext h w
    have eq := same _ (group_bound h w.k)
    simp only [need, factor, eq 0 (by decide), eq 1 (by decide),
      eq 2 (by decide), eq 3 (by decide)]
  have row (h : Bool) (k : ℕ) :
      fit q D p f (groupOf h k) = fit q D r f (groupOf h k) := by
    funext j
    by_cases hj : j < 4
    · simp only [fit, if_pos hj, same _ (group_bound h k) j hj]
    · simp only [fit, if_neg hj, needs]
  funext h z w
  simp only [P, row h w.k]

theorem chain_price_eq (u q : ℕ) (p r : ℕ → Menu) (L : Bool → Window → ℕ) (m : ℕ)
    (same : ∀ n ≤ m, ∀ g < 6, ∀ j < 4, p n g j = r n g j) :
    P q (chain u q p L m) = P q (chain u q r L m) := by
  induction m with
  | zero =>
    simp only [chain]
    exact fit_price_eq _ _ _ _ _ (same 0 le_rfl)
  | succ m ih =>
    have prev := ih (fun n hn => same n (by omega))
    simp only [chain, cost, prev]
    exact fit_price_eq _ _ _ _ _ (same (m+1) le_rfl)

#print axioms chain_price_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
