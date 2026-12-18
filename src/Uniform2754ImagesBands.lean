import Uniform2754ImagesBank
import Uniform2754ImagesAdaptive
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

structure Rows (l u : ℕ) (A : Type) where
  ask : A ↪ Query
  inside : ∀ a, ∃ j, l ≤ j ∧ j ≤ u ∧ j ≤ 3 ∧ band j (ask a)

variable {A B : Type} {l m u : ℕ}
def single (r : Row l A) (hl : l ≤ 3) : Rows l l A :=
  ⟨r.ask,fun a => ⟨l,le_rfl,le_rfl,hl,r.inside a⟩⟩

def append (r : Rows l m A) (s : Rows (m+1) u B) (lo : l ≤ m) (hi : m < u) : Rows l u (A ⊕ B) where
  ask := {
    toFun := Sum.elim r.ask s.ask
    inj' := by
      have sep : ∀ a b, r.ask a ≠ s.ask b := by
        intro a b e
        obtain ⟨i,_,h,t,w⟩ := r.inside a
        obtain ⟨j,k,_,v,y⟩ := s.inside b
        rw [e] at w
        have := apart t v w y
        omega
      rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (r.ask.injective h)
      · exact (sep a b h).elim
      · exact (sep b a h.symm).elim
      · exact congrArg Sum.inr (s.ask.injective h) }
  inside := by
    rintro (a|b)
    · obtain ⟨i,p,q,t,w⟩ := r.inside a
      exact ⟨i,p,by omega,t,w⟩
    · obtain ⟨i,p,q,t,w⟩ := s.inside b
      exact ⟨i,by omega,q,t,w⟩

def lift (r : Rows 0 3 A) (D : Finset Query) (cover : ∀ a, r.ask a ∈ D) :
    A ↪ Upper D where
  toFun a := ⟨⟨r.ask a,cover a⟩,by
    obtain ⟨i,_,h,_,w⟩ := r.inside a
    unfold band at w
    split at w
    · exact Or.inl w
    · exact Or.inr ⟨i,by omega,h,w⟩⟩
  inj' := fun _ _ h => r.ask.injective (congrArg (fun q : Upper D => q.val.val) h)
#print axioms lift
end
end Alias29.U2754.Images.Bank
