import Uniform2752InteriorBandByDate

/-! Keep position tags on the small markers. The coefficient is then
attached to a unique ordered list even though the monomial is a set. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Encoding (ι : Type) (J : Finset ι) (n : ℕ) where
  tag : ((Fin n × Marker) × Fin (n+1) × Fin n) ↪ ι
  fresh : ∀ t, tag t ∉ J

namespace Encoding
variable {ι : Type} {J : Finset ι} {n k : ℕ} (e : Encoding ι J n)
  (len : k ≤ n) {M : Finset ι}

def index (M : Finset ι) (p : Fin k → Marker) (i : Fin k) :=
  e.tag ((Fin.castLE len i,p i),⟨min M.card n,by omega⟩,
    Fin.castLE len (ByDate.order (fun j => (p j).1.val) i))

def mon (M : Finset ι) (p : Fin k → Marker) := M ∪ univ.image (e.index len M p)

theorem index_inj (p : Fin k → Marker) : Function.Injective (e.index len M p) := by
  intro i j eq
  exact Fin.ext (congrArg (@Fin.val n) (Prod.mk.inj (Prod.mk.inj (e.tag.injective eq)).1).1)

theorem common (sub : M ⊆ J) (p : Fin k → Marker) : e.mon len M p ∩ J = M := by
  ext i
  rw [mem_inter,mon,mem_union]
  refine ⟨fun h => ?_,fun h => ⟨Or.inl h,sub h⟩⟩
  rcases h with ⟨hi|hi,hj⟩
  · exact hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact False.elim (e.fresh _ hj)

theorem tail (sub : M ⊆ J) (p : Fin k → Marker) :
    e.mon len M p \ J = univ.image (e.index len M p) := by
  ext i
  rw [mem_sdiff,mon,mem_union]
  constructor
  · rintro ⟨h|h,ne⟩
    · exact False.elim (ne (sub h))
    exact h
  intro h
  refine ⟨Or.inr h,?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact e.fresh _

def places (sub : M ⊆ J) (p : Fin k → Marker) :
    Fin k ≃ ↥(e.mon len M p \ J) :=
  Equiv.ofBijective (fun i => ⟨e.index len M p i,by
    rw [e.tail len sub p]
    exact mem_image_of_mem _ (mem_univ _)⟩) (by
    refine ⟨fun i j eq => e.index_inj len (M := M) p (congrArg Subtype.val eq),?_⟩
    intro y
    have h := (show e.mon len M p \ J ⊆ univ.image (e.index len M p) from
      (e.tail len sub p).subset) y.property
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact ⟨i,Subtype.ext eq⟩)

theorem recover {k' : ℕ} (len' : k' ≤ n) {N : Finset ι} (sub : M ⊆ J) (sub' : N ⊆ J)
    {p : Fin k → Marker} {q : Fin k' → Marker} (eq : e.mon len M p = e.mon len' N q) :
    M = N ∧ k = k' := by
  have fixed := e.common len sub p
  rw [eq,e.common len' sub' q] at fixed
  have size := Fintype.card_congr (e.places len sub p)
  rw [eq] at size
  exact ⟨fixed.symm,by simpa only [Fintype.card_fin] using size.trans (Fintype.card_congr (e.places len' sub' q)).symm⟩

theorem injective (sub : M ⊆ J) : Function.Injective (e.mon len M) := by
  intro p q eq
  have t := e.tail len sub p
  rw [eq,e.tail len sub q] at t
  funext i
  have mem := mem_image_of_mem (e.index len M p) (mem_univ i)
  rw [← t] at mem
  obtain ⟨j,_,h⟩ := mem_image.mp mem
  obtain ⟨same,hj⟩ := Prod.mk.inj (Prod.mk.inj (e.tag.injective h)).1
  have ji : j = i := Fin.ext (congrArg (@Fin.val n) same)
  subst j
  exact hj.symm

#print axioms places
#print axioms recover
#print axioms injective
end Encoding
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
