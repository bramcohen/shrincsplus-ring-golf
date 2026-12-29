import Uniform2752InteriorBandMatching

/-! Encode an assignment's chosen excesses as a configuration.
The last record of a label can be used at most once, so a subset
of the available heads still gives a matching. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ : Type} [LinearOrder ρ]

structure Plan (M : Model ι ρ) (I : Finset ρ) where
  terms : ρ → Finset ι
  valid : ∀ t ∈ I, terms t ∈ M.Mon t
  outside : ∀ t ∉ I, terms t = ∅

variable {M : Model ι ρ} {I : Finset ρ}

namespace Plan
variable (p : M.Plan I)

def present := M.Y ∪ I.biUnion p.terms

structure Sources (p : M.Plan I) where
  heads : Finset ι
  tail : ι → ι
  sub : heads ⊆ p.present
  last : Set.InjOn tail heads
  source : ∀ y ∈ heads, ∃ t ∈ I, M.root (tail y) = some t ∧
    tail y ∈ p.terms t ∧ M.allowed t y

namespace Sources
variable {p} (s : p.Sources)

def config (A : Finset ι) (t : ρ) : Conf ι :=
  (p.terms t,fun y => if y ∈ A ∧ M.root (s.tail y) = some t then some (s.tail y) else none)

theorem sites (A : Finset ι) : M.U I (s.config A) = p.present := rfl

theorem valid {A : Finset ι} (sub : A ⊆ s.heads) : M.ok I (s.config A) := by
  have edge (t : ρ) (y x : ι) (h : (s.config A t).2 y = some x) :
      y ∈ A ∧ M.root (s.tail y) = some t ∧ s.tail y = x := by
    simpa [config,and_assoc] using h
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨p.valid t ht,?_,?_⟩
    · intro y x h
      obtain ⟨hy,r,rfl⟩ := edge t y x h
      obtain ⟨u,_,u0,m,a⟩ := s.source y (sub hy)
      have e := Option.some.inj (r.symm.trans u0)
      subst u
      exact ⟨m,a⟩
    intro y z x h k
    obtain ⟨a,_,i⟩ := edge t y x h
    obtain ⟨b,_,j⟩ := edge t z x k
    exact s.last (sub a) (sub b) (i.trans j.symm)
  · intro t ht
    refine Prod.ext (p.outside t ht) (funext fun y => ?_)
    change (if _ then some _ else none) = none
    refine if_neg (fun h => ?_)
    obtain ⟨u,hu,r,_⟩ := s.source y (sub h.1)
    exact ht ((Option.some.inj (r.symm.trans h.2)) ▸ hu)
  · intro t _ y h
    simp [config] at h
    exact s.sub (sub h.1)
  intro t _ u _ y h k
  simp [config] at h k
  exact Option.some.inj (h.2.symm.trans k.2)

theorem used {A : Finset ι} (sub : A ⊆ s.heads) (y : ι) :
    (∃ t ∈ I, (s.config A t).2 y ≠ none) ↔ y ∈ A := by
  constructor
  · rintro ⟨t,_,h⟩
    simp [config] at h
    exact h.1
  intro hy
  obtain ⟨t,ht,r,_⟩ := s.source y (sub hy)
  exact ⟨t,ht,by simp [config,hy,r]⟩

theorem inject : Set.InjOn s.config s.heads.powerset := by
  intro A ha B hb eq
  ext y
  rw [← s.used (mem_powerset.mp ha),← s.used (mem_powerset.mp hb),eq]

#print axioms inject
#print axioms valid
end Sources
end Plan
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
