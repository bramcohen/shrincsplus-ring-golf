import Uniform2754HighSourceOrderedEventOrdCoreImage
import Uniform2754HighSourceOrderedEventOrdCoreCap

/-! The same bits give equal core sums at any initial site. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem core_path (path ref : ℕ → Site) (bits : ℕ → Bool)
    (hp : ∀ t, path (t+1) = step (path t) (bits t))
    (hr : ∀ t, ref (t+1) = step (ref t) (bits t))
    (q : ℚ) (r F a b : ℕ → ℚ) (n : ℕ) :
    GC q r F (fullRoots path bits) a b n 0 ∅ =
      GC q r F (fullRoots ref bits) a b n 0 ∅ := by
  choose f hf using fun t x => off_surj path t (off ref t x)
  have hi (t : ℕ) : Function.Injective (f t) := by
    intro x y h
    apply off_inj ref t
    rw [← hf,← hf,h]
  have hs (t : ℕ) (x : Site) : f t (sh x) = sh (f t x) := by
    have h (p : ℕ → Site) (y : Site) : off p t (sh y) = off p t y + 1024 := by
      unfold off
      rw [sh_zc]
      ring
    apply off_inj path t
    rw [hf,h,h,hf]
  have hk (t : ℕ) (x : Site) (v : Bool) : f (t+1) (step x v) = step (f t x) v := by
    apply off_inj path (t+1)
    rw [hf,off_step ref bits hr,off_step path bits hp,hf]
  have hR : (fun i => (fullRoots ref bits i).image (f i)) = fullRoots path bits := by
    funext i
    unfold fullRoots
    split
    · rename_i he
      rw [image_singleton]
      congr 1
      apply off_inj path i
      rw [hf,off_rt ref bits hr he.1,off_rt path bits hp he.1]
    · simp
  simpa only [hR,image_empty] using core_image f hi hs hk q r F (fullRoots ref bits) a b n 0 ∅

def reference (h : Bool) : ℕ → Site
  | 0 => ⟨0,by decide⟩
  | t+1 => step (reference h t) ((rows h).bits t)

theorem reference_step (h : Bool) (t : ℕ) :
    reference h (t+1) = step (reference h t) ((rows h).bits t) := by rw [reference]

#print axioms core_path
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
