import Uniform2752InteriorBandLateFull
import Uniform2752InteriorBandLateForest
import Uniform2752InteriorFoldCoverage

/-! A valid unresolved late root with neither singleton occupied
has a fully occupied term. Height one needs only the far endpoint. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open EndTree
set_option autoImplicit false

theorem late_term {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ)
    (v : ℕ → ℕ) (t : ℕ) (ht : t < 44) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) (b : ℕ) (bit : b ≤ 1) :
    ∃ A ∈ forest (44-t) b, ∀ a ∈ A, ∃ l, f.marker p (t+2) a.1 a.2 l := by
  obtain ⟨J,nV⟩ := claim1 p w u v t ht ok un nD nO
  rw [← hf] at J nV
  let P : Mark → Prop := fun a => ∃ l, f.marker p (t+2) a.1 a.2 l
  have full : Full P (44-t) 0 0 (44-t) := by
    intro z lo hi
    have hz := FrameOf.completeCover f p (t+2) J nV z (by simpa using lo)
      (by simpa [Geometry.size] using hi)
    obtain ⟨i,lt,x,l,m,c⟩ := hz
    exact ⟨i,Nat.zero_le _,lt,x,⟨l,m⟩,c⟩
  unfold forest
  split
  next e =>
    rw [e] at full
    exact ⟨_,Finset.mem_singleton_self _,by simpa [P] using endpoint full b bit⟩
  exact witness (by omega) full

#print axioms late_term
end Short2755.Primary.RootGame.Alias29.Contacts.Cover
