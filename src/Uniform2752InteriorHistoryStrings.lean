import Uniform2752InteriorBandWordCount
import Uniform2752InteriorBandArrivalLaw

/-! InteriorHistory2752 §7. A permutation of the extra arrivals
determines a date string and one permutation per date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev StringAt (m : ℕ) (D : Type) := Fin m → D

def ties (a : StringAt m D) := ∏ d, (Fintype.card {i // a i = d}).factorial

def withinDate (a : StringAt m D) (σ : Equiv.Perm (Fin m))
    (preserve : ∀ i, a (σ i) = a i) (d : D) : Equiv.Perm {i // a i = d} where
  toFun i := ⟨σ i.val,(preserve i.val).trans i.property⟩
  invFun i := ⟨σ.symm i.val,by
    have h := preserve (σ.symm i.val)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans i.property⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply _)
  right_inv i := Subtype.ext (σ.apply_symm_apply _)

variable (p : StringAt m D → Equiv.Perm (Fin m))

def canonical (a : StringAt m D) : StringAt m D := a ∘ p a

def strings (a : StringAt m D) := univ.filter fun x => canonical p x = a

def Invariant := ∀ (x : StringAt m D) (σ : Equiv.Perm (Fin m)),
  canonical p (x ∘ σ) = canonical p x

theorem strings_lower (inv : Invariant p) (a : StringAt m D)
    (fixed : canonical p a = a) :
    m.factorial ≤ (strings p a).card * ties a := by
  let V := ∀ d, Equiv.Perm {i // a i = d}
  let τ (σ : Equiv.Perm (Fin m)) := (p (a ∘ σ)).trans σ
  have mem (σ : Equiv.Perm (Fin m)) : canonical p (a ∘ σ) = a :=
    (inv a σ).trans fixed
  have pres (σ : Equiv.Perm (Fin m)) : ∀ i, a (τ σ i) = a i :=
    fun i => congrFun (mem σ) i
  let key (σ : Equiv.Perm (Fin m)) : ↥(strings p a) × V :=
    (⟨a ∘ σ,mem_filter.mpr ⟨mem_univ _,mem σ⟩⟩,withinDate a (τ σ) (pres σ))
  have inj : Function.Injective key := by
    intro σ π eq
    have word : a ∘ σ = a ∘ π := congrArg (fun z => z.1.val) eq
    have same (i : Fin m) : τ σ i = τ π i :=
      congrArg (fun z : ↥(strings p a) × V => (z.2 (a i) ⟨i,rfl⟩).val) eq
    apply Equiv.ext
    intro j
    obtain ⟨i,rfl⟩ := (p (a ∘ σ)).surjective j
    have h := same i
    change σ (p (a ∘ σ) i) = π (p (a ∘ π) i) at h
    rwa [← word] at h
  have h := Fintype.card_le_of_injective key inj
  simpa only [V,ties,Fintype.card_prod,Fintype.card_coe,Fintype.card_pi,
    Fintype.card_perm,Fintype.card_fin] using h

#print axioms strings_lower
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
