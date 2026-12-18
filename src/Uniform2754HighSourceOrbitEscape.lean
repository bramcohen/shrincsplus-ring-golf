import Uniform2754HighSourceOrbitRelease
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {a w : Path} {j t : ℕ}

theorem apart2 (p : apart (a.site j) (w.site j) 1) :
    leave (a.site j) (w.site j) := by
  obtain ⟨⟨d,l,u,z⟩,n⟩ := p
  exact Or.inl ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem departed (p : leave (a.site j) (w.site j)) (le : j≤t) (hi : t<j+9) :
    apart (a.site t) (w.site t) 1023 := by
  rcases le.eq_or_lt with e|e
  · subst t
    rcases p with h|h
    · obtain ⟨⟨d,l,u,z⟩,n⟩ := h
      exact ⟨⟨d,by omega,by omega,z⟩,n⟩
    exact outerApart h
  have u : t-(j+1)≤7 := by omega
  have q := size_mono u
  change _ ≤ 128 at q
  have h := shortDistance p (t-(j+1)) u
  rw [Nat.add_sub_of_le e] at h
  obtain ⟨⟨d,l,v,z⟩,n⟩ := h
  exact ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem stillNarrow (p : apart (a.site j) (w.site j) 1) (le : j≤t) (hi : t<j+10) :
    apart (a.site t) (w.site t) 1023 := by
  have u : t-j≤9 := by omega
  have q := size_mono u
  change _ ≤ 512 at q
  have h := distance p (t-j) (by omega)
  rw [Nat.add_sub_of_le le] at h
  obtain ⟨⟨d,l,v,z⟩,n⟩ := h
  exact ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem escape (p : leave (a.site j) (w.site j)) (low : 1≤j) (le : j≤t) (hi : t<8) :
    a.site (t+1)≠Sibling w t ∧ Sibling a t≠Sibling w t ∧
      ∀ c,¬Pair (a.site (t+1)) (step (Sibling w t) c) := by
  have z := departed p le (show t<j+9 by omega)
  rw [Path.follows,Sibling,Sibling]
  refine ⟨miss z le_rfl _ _,miss z le_rfl _ _,?_⟩
  intro c
  rcases le.eq_or_lt with h|h
  · subst t
    exact noPair (rise p _ _) (by decide) c
  have u : t-(j+1)≤5 := by omega
  have q := size_mono u
  change _ ≤ 32 at q
  have e := shortDistance p (t-(j+1)) (by omega)
  rw [Nat.add_sub_of_le h] at e
  exact noPair (spread e (by omega) _ _) (by omega) c

theorem neverVisit (p : leave (a.site j) (w.site j)) (low : 1≤j) (le : j≤t) (hi : t<8) :
    ¬(a.site (t+1)=Sibling w t) := (escape p low le hi).1
#print axioms escape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
