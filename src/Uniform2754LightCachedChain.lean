import Uniform2754LightMenuAdvance
import Uniform2754LightTagBlocks

/-! UNTESTED. Check the terminal row and six successor rows separately.
Each successor reads only its predecessor's stored tags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

namespace FitMenu

def cached (base : ℕ → Menu) (tags : ℕ → ℕ → ℕ) (m : ℕ) :=
  restore (base m) (tags m)

structure CacheOK (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (tags : ℕ → ℕ → ℕ) : Prop where
  last : checkTags (tags 0)
    (fit q (4000 * 2^144) (base 0) (fun h w => L h w * H q)) 0 384 = true
  next : ∀ m < 6, checkTags (tags (m+1))
    (advanceMenu u (7-(m+1)) q (base (m+1)) (cached base tags m)) 0 384 = true

structure CacheThrough (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (tags : ℕ → ℕ → ℕ) (stop : ℕ) : Prop where
  last : checkTags (tags 0)
    (fit q (4000 * 2^144) (base 0) (fun h w => L h w * H q)) 0 384 = true
  next : ∀ m < stop, checkTags (tags (m+1))
    (advanceMenu u (7-(m+1)) q (base (m+1)) (cached base tags m)) 0 384 = true

theorem CacheThrough.exact {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop : ℕ} (ok : CacheThrough u q base L tags stop) (m : ℕ) (hm : m ≤ stop) :
    cached base tags m = chain u q base L m := by
  induction m with
  | zero =>
    rw [chain]
    exact restore_eq q (4000 * 2^144) (base 0) (fun h w => L h w * H q)
      (tags 0) (checkTags_all ok.last)
  | succ m ih =>
    have saved := ih (by omega)
    rw [← advanceMenu_eq, ← saved]
    exact restore_eq q (1000 * advanceUnit u (7-(m+1)) q 1) (base (m+1))
      (fun h w => 999 * stageCost u (7-(m+1)) q (cached base tags m) h w)
      (tags (m+1)) (checkTags_all (ok.next m (by omega)))

theorem CacheThrough.take {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop : ℕ} (ok : CacheThrough u q base L tags stop)
    (n : ℕ) (hn : n ≤ stop) : CacheThrough u q base L tags n :=
  ⟨ok.last, fun m hm => ok.next m (lt_of_lt_of_le hm hn)⟩

theorem CacheThrough.extend {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} {stop : ℕ} (ok : CacheThrough u q base L tags stop)
    (step : checkTags (tags (stop+1))
      (advanceMenu u (7-(stop+1)) q (base (stop+1)) (cached base tags stop)) 0 384 = true) :
    CacheThrough u q base L tags (stop+1) := by
  refine ⟨ok.last, ?_⟩
  intro m hm
  by_cases h : m = stop
  · subst m
    exact step
  · exact ok.next m (by omega)

theorem CacheOK.through {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} (ok : CacheOK u q base L tags) (n : ℕ) (hn : n ≤ 6) :
    CacheThrough u q base L tags n :=
  ⟨ok.last, fun m hm => ok.next m (lt_of_lt_of_le hm hn)⟩

#print axioms CacheThrough.extend
theorem CacheOK.exact {u q : ℕ} {base : ℕ → Menu} {L : Bool → Window → ℕ}
    {tags : ℕ → ℕ → ℕ} (ok : CacheOK u q base L tags) (m : ℕ) (hm : m ≤ 6) :
    cached base tags m = chain u q base L m := by
  exact (ok.through m hm).exact m le_rfl

#print axioms CacheThrough.exact
#print axioms CacheOK.exact
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
