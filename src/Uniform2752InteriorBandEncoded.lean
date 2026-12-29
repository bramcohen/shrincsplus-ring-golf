import Uniform2752InteriorBandFirstLists
import Uniform2752InteriorBandCatalogPayment

/-! Recover the catalog from encoded lists and the assignment
of requests to physical marker indices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

variable {g : Family ι} {J : Finset ι} {n : ℕ} {x : ι → Arc}

structure Encoded (g : Family ι) (a : Small.FirstLists ι J x n) : Prop where
  markers : g.markers g.first = a.markers
  coeff : g.coeff g.first = a.coeff
  coords : ∀ i ∈ J, g.indexed i (x i)
  valid : ∀ i ∈ J, x i ∈ arcs
  least : ∀ S ∈ a.sets, Minimal S
  role : ∀ i : Fin n, ∀ p : Small.Marker, ∀ m : Fin (n+1), ∀ r : Fin n, Small.inside p →
    (g.request (a.enc.tag ((i,p),m,r))).role = .first g.first (Small.age p) ∧
    (g.request (a.enc.tag ((i,p),m,r))).coord = p.2.val

namespace Encoded
variable {a : Small.FirstLists ι J x n}

section
variable (h : g.Encoded a)
include h in
theorem mon_eq : (g.layout w).model.Mon g.first = a.markers := by
  ext m
  refine ⟨fun hm => h.markers ▸ g.markers_of w hm,fun hm => ?_⟩
  rw [Layout.member,Layout.valid,if_pos (show g.first = (g.layout w).first from rfl)]
  refine ⟨by change m ∈ g.markers g.first; rwa [h.markers],?_⟩
  obtain ⟨S,hS,p,hp,rfl⟩ := a.cover hm
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact ⟨_,(h.coords i (a.sub S hi)).1⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,(h.role (Fin.castLE (a.len S) j) (p j) _ _ (a.inside S p hp j)).1⟩

#print axioms mon_eq
end

def batch (h : g.Encoded a) (S : Finset Arc) : g.Batch J x where
  fixed := a.fixed S
  sub := a.sub S
  inj := a.inj S
  k := a.k S
  G := a.G S
  denom := a.denom S
  pos := a.pos S
  F := if S ∈ a.sets then a.lists S else ∅
  mon := a.mon S
  common p _ := a.enc.common (a.len S) (a.sub S) p
  coeff p hp := by
    split at hp
    · rw [h.coeff]
      exact a.coeff_eq (by assumption) p
    contradiction
  tail p hp := by
    have mem : p ∈ a.lists S := by split at hp <;> first | assumption | contradiction
    refine ⟨a.enc.places (a.len S) (a.sub S) p,fun i => ?_⟩
    have inside := a.inside S p mem i
    exact ⟨inside,h.role (Fin.castLE (a.len S) i) (p i) _ _ inside⟩

def catalog (h : g.Encoded a) : Catalog g J x where
  sets := a.sets
  batch := h.batch
  coords := h.coords
  valid := h.valid
  least := h.least
  image := a.image
  cover m hm := by
    rw [h.markers] at hm
    obtain ⟨S,hS,p,hp,e⟩ := a.cover hm
    exact ⟨S,hS,p,by simpa only [batch,if_pos hS] using! hp,e⟩

#print axioms catalog
end Encoded

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
