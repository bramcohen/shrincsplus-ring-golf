import Uniform2754LightMenuFit

/-! UNTESTED. A fitted continuation needs exactly six rows of
sixty-four tag slots. The four bases come from the input menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000

namespace FitMenu

def restore (p : Menu) (tags : ℕ → ℕ) : Menu :=
  fun g j => if j < 4 then p g j else
    if g < 6 ∧ j < 68 then tags (64*g+(j-4)) else 0

theorem restore_eq (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (tags : ℕ → ℕ)
    (ok : ∀ g < 6, ∀ t < 64, tags (64*g+t) = fit q D p f g (4+t)) :
    restore p tags = fit q D p f := by
  funext g j
  by_cases base : j < 4
  · simp only [restore, fit, if_pos base]
  rw [restore, if_neg base]
  split
  · rename_i live
    have h := ok g live.1 (j-4) (by omega)
    rw [show 4+(j-4)=j by omega] at h
    exact h
  · rename_i out
    rw [fit, if_neg base]
    symm
    refine le_antisymm ?_ (Nat.zero_le _)
    apply (field_le _ _ _ _ _).mpr
    intro h w hw hg hj
    have group : groupOf h w.k < 6 := by cases h <;> simp [groupOf] <;> omega
    have bound : tag w < 68 := by
      obtain ⟨_, hx, hy, hz, _⟩ := hw
      unfold tag
      omega
    exact False.elim (out ⟨hg ▸ group, hj ▸ bound⟩)

theorem restore_slot (p : Menu) (tags : ℕ → ℕ) {g t : ℕ} (hg : g < 6) (ht : t < 64) :
    restore p tags g (4+t) = tags (64*g+t) := by
  rw [restore, if_neg (by omega), if_pos ⟨hg, by omega⟩, show 4+t-4=t by omega]

#print axioms restore_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
