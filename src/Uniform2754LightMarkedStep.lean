import Uniform2754LightTicketTable
import Uniform2754LightLiveCache
import Uniform2754LightSparsePass

/-! UNTESTED. Compute the marked fields of just the requested menu.
At index zero the calculation needs no predecessor at all. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

def probeMenu (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (tags : ℕ → ℕ → ℕ) : ℕ → Menu
  | 0 => liveFit q (4000 * 2^144) (base 0) (fun h w => L h w * H q)
  | m+1 => liveFit q (1000 * advanceUnit u (7-(m+1)) q 1) (base (m+1))
      (fun h w => 999 * sparsePass u (7-(m+1)) q (cached base tags m) h true w)

theorem probeMenu_eq (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (tags : ℕ → ℕ → ℕ) (n : ℕ)
    (saved : 0 < n → CacheThrough u q base L tags (n-1)) :
    probeMenu u q base L tags n = chain u q base L n := by
  cases n with
  | zero => rw [probeMenu, liveFit_eq, chain]
  | succ m =>
    have prev : cached base tags m = chain u q base L m :=
      (saved (by omega)).exact m (by omega)
    simp only [probeMenu, liveFit_eq, sparsePass_stage, prev]
    exact advanceMenu_eq u q m base L

theorem chain_base (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (n g j : ℕ) (hj : j < 4) : chain u q base L n g j = base n g j := by
  cases n <;> rw [chain] <;> simp only [fit, if_pos hj]

#print axioms probeMenu_eq
#print axioms chain_base
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
