import Uniform2754HighSourceOrderedEventOrdCoreReflect

/-! It suffices to bound core sums for paths starting at zero with
bit 9 set. The choice of initial site and the orientation are independent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Reflect
open Finset ForestMass
open scoped Classical
noncomputable section

def path (bits : ℕ → Bool) : ℕ → Site
  | 0 => ⟨0,by decide⟩
  | t+1 => step (path bits t) (bits t)

theorem path_step (bits : ℕ → Bool) (t : ℕ) :
    path bits (t+1) = step (path bits t) (bits t) := by rw [path]

theorem roots (p : ℕ → Site) (bits : ℕ → Bool) (t : ℕ) :
    (fullRoots p bits t).image site = fullRoots (site ∘ p) (fun i => !bits i) t := by
  unfold fullRoots
  split <;> simp [rt,child]

theorem complement (p : ℕ → Site) (bits : ℕ → Bool)
    (hp : ∀ t, p (t+1) = step (p t) (bits t))
    (q : ℚ) (r F a b : ℕ → ℚ) (n : ℕ) :
    GC q r F (fullRoots p bits) a b n 0 ∅ =
      GC q r F (fullRoots (path fun i => !bits i) (fun i => !bits i)) a b n 0 ∅ := by
  have h (t : ℕ) : (site ∘ p) (t+1) = step ((site ∘ p) t) (!bits t) := by
    simp only [Function.comp_apply,hp,child]
  refine Eq.trans ?_ (core_path (site ∘ p) _ (fun i => !bits i) h (path_step _) q r F a b n)
  simpa only [roots,image_empty] using (core q r F (fullRoots p bits) a b n 0 ∅).symm

theorem oriented (p : ℕ → Site) (bits : ℕ → Bool)
    (hp : ∀ t, p (t+1) = step (p t) (bits t))
    (q : ℚ) (r F a b : ℕ → ℚ) (n : ℕ) {C : ℚ}
    (h : ∀ w : ℕ → Bool, w 9 = true →
      GC q r F (fullRoots (path w) w) a b n 0 ∅ ≤ C) :
    GC q r F (fullRoots p bits) a b n 0 ∅ ≤ C := by
  cases e : bits 9 with
  | false =>
    rw [complement p bits hp]
    exact h _ (by simp [e])
  | true =>
    rw [core_path p (path bits) bits hp (path_step bits)]
    exact h bits e

#print axioms oriented
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Reflect
