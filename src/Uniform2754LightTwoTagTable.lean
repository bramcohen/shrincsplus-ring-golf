import Uniform2754LightRootPrevious
import Uniform2754LightLiveCache

/-! UNTESTED. Tag numbers divisible by four are packed consecutively,
with sixteen entries for each of six groups. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

def twoTagMenu (base : Menu) (slots : ℕ → ℕ) : Menu :=
  fun g j => if j < 4 then base g j else slots (16*g+(j-4)/4)

def checkTwoTags (p : Menu) (slots : ℕ → ℕ) : Bool :=
  (List.range 96).all fun n => slots n == p (n/16) (4+4*(n%16))

theorem sameTwoTags_of_check (u q : ℕ) (base prev : Menu) (slots : ℕ → ℕ)
    (ok : checkTwoTags (liveStep u 2 q base prev) slots = true) :
    SameTwoTags (advanceMenu u 2 q base prev) (twoTagMenu base slots) := by
  rw [liveStep, liveFit_eq] at ok
  change checkTwoTags (advanceMenu u 2 q base prev) slots = true at ok
  constructor
  · intro g _ j hj
    simp only [advanceMenu, fit, twoTagMenu, if_pos hj]
  · intro g hg d hd
    simp only [checkTwoTags, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
    have h := ok (16*g+d) (by omega)
    rw [show (16*g+d)/16=g by omega, show (16*g+d)%16=d by omega] at h
    rw [twoTagMenu, if_neg (by omega), show (4+4*d-4)/4=d by omega]
    exact h.symm

#print axioms sameTwoTags_of_check
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
