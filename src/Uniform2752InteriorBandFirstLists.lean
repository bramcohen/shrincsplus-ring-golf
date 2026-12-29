import Uniform2752InteriorBandEncoding
import Uniform2752InteriorBandArcs

/-! The marker family and its coefficient function are determined
by the large set and its admissible ordered small lists. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false

structure FirstLists (ι : Type) (J : Finset ι) (x : ι → Arc) (n : ℕ) where
  enc : Encoding ι J n
  sets : Finset (Finset Arc)
  fixed : Finset Arc → Finset ι
  sub : ∀ S, fixed S ⊆ J
  inj : ∀ S, Set.InjOn x (↑(fixed S) : Set ι)
  image : ∀ S ∈ sets, (fixed S).image x = S
  k : Finset Arc → ℕ
  len : ∀ S, k S ≤ n
  G : Finset Arc → Finset ℤ
  denom : Finset Arc → ℚ
  pos : ∀ S, 0 < denom S
  lists : ∀ S, Finset (Fin (k S) → Marker)
  inside : ∀ S, ∀ p ∈ lists S, ∀ i, Small.inside (p i)

namespace FirstLists
variable {ι : Type} {J : Finset ι} {n : ℕ} {x : ι → Arc} (a : FirstLists ι J x n)

def mon (S : Finset Arc) := a.enc.mon (a.len S) (a.fixed S)

def markers := a.sets.biUnion fun S => (a.lists S).image (a.mon S)

def value (S : Finset Arc) (p : Fin (a.k S) → Marker) :=
  (∏ j, weight (a.G S) (p j)) / a.denom S

def read (m : Finset ι) : Finset Arc := (m ∩ J).image x

def coeff (m : Finset ι) :=
  let S := read (J := J) (x := x) m
  if h : ∃ p, a.mon S p = m then a.value S h.choose else 0

theorem coeff0 (m : Finset ι) : 0 ≤ a.coeff m := by
  unfold coeff
  dsimp only
  split
  · exact div_nonneg (prod_nonneg fun _ _ => weight_nonneg _ _) (a.pos _).le
  exact le_rfl

theorem coeff_eq {S : Finset Arc} (hS : S ∈ a.sets) (p : Fin (a.k S) → Marker) :
    a.coeff (a.mon S p) = a.value S p := by
  have eq : read (J := J) (x := x) (a.mon S p) = S := by
    rw [read,mon,a.enc.common (a.len S) (a.sub S),a.image S hS]
  unfold coeff
  rw [eq]
  dsimp only
  have h : ∃ q, a.mon S q = a.mon S p := ⟨p,rfl⟩
  rw [dif_pos h]
  exact congrArg (a.value S) (a.enc.injective (a.len S) (a.sub S) h.choose_spec)

theorem mem {S : Finset Arc} (hS : S ∈ a.sets) {p : Fin (a.k S) → Marker}
    (hp : p ∈ a.lists S) : a.mon S p ∈ a.markers :=
  mem_biUnion.mpr ⟨S,hS,mem_image_of_mem _ hp⟩

theorem cover {m : Finset ι} (hm : m ∈ a.markers) :
    ∃ S ∈ a.sets, ∃ p ∈ a.lists S, a.mon S p = m := by
  obtain ⟨S,hS,h⟩ := mem_biUnion.mp hm
  exact ⟨S,hS,mem_image.mp h⟩

#print axioms coeff_eq
#print axioms cover
end FirstLists
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
