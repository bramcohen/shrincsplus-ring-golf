import Uniform2754LightMenuChain

/-! UNTESTED. The fitted menu chain reads only the four occupancy columns j < 4 of the bases.
`fit` keeps the columns j < 4 of its input and computes the others from `need`, whose `factor` reads only
`b 0 .. b 3`. So two base families that agree on the columns j < 4 at every stage give the same chain, whatever
sits in the tag slots j >= 4 (padding of a packed layout included). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000

namespace FitMenu

theorem factor_congr (q D : ℕ) (p p' : Menu) (same : ∀ g, ∀ j < 4, p g j = p' g j)
    (h : Bool) (w : Window) : factor q D p h w = factor q D p' h w := by
  simp only [factor, same (groupOf h w.k) 0 (by decide), same (groupOf h w.k) 1 (by decide),
    same (groupOf h w.k) 2 (by decide), same (groupOf h w.k) 3 (by decide)]

theorem fit_congr (q D : ℕ) (p p' : Menu) (f : Bool → Window → ℕ)
    (same : ∀ g, ∀ j < 4, p g j = p' g j) : fit q D p f = fit q D p' f := by
  have need_eq : need q D p f = need q D p' f := by
    funext h w
    simp only [need, factor_congr q D p p' same h w]
  funext g j
  simp only [fit]
  by_cases hj : j < 4
  · rw [if_pos hj, if_pos hj]
    exact same g j hj
  · rw [if_neg hj, if_neg hj, need_eq]

theorem chain_congr (u q : ℕ) (base base' : ℕ → Menu) (L : Bool → Window → ℕ) (m : ℕ)
    (same : ∀ n ≤ m, ∀ g, ∀ j < 4, base n g j = base' n g j) :
    chain u q base L m = chain u q base' L m := by
  induction m with
  | zero =>
    simp only [chain]
    exact fit_congr _ _ _ _ _ (same 0 le_rfl)
  | succ m ih =>
    have ih' := ih (fun n hn => same n (by omega))
    simp only [chain]
    rw [ih']
    exact fit_congr _ _ _ _ _ (same (m+1) le_rfl)

/-- Any padding of the tag slots leaves the chain unchanged. -/
theorem chain_pad (u q : ℕ) (base : ℕ → Menu) (pad : ℕ → ℕ → ℕ → ℕ)
    (L : Bool → Window → ℕ) (m : ℕ) :
    chain u q (fun n g j => if j < 4 then base n g j else pad n g j) L m = chain u q base L m :=
  chain_congr u q _ _ L m (fun n _ g j hj => by simp only [if_pos hj])

#print axioms factor_congr
#print axioms fit_congr
#print axioms chain_congr
#print axioms chain_pad
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
