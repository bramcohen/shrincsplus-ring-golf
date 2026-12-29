import Uniform2752InteriorBandFrameSweep
import Uniform2752InteriorBandTargetColumns

/-! Build a layout over indexed requests. Occurrences may share a
physical point, as for a repeated arrival. First-root coordinates
use the target's sibling frame throughout. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Request (j : Slot) where
  role : Role
  coord : ℕ
  limit : role.date ≤ 45
  valid : Target.Valid j role coord

structure Family (ι : Type) where
  first : Slot
  early : first.val ≤ 27
  request : ι → Request first
  markers : Slot → Finset (Finset ι)
  coeff : Slot → Finset ι → ℚ
  donor : ι → ℚ
  coeff0 : ∀ t m, 0 ≤ coeff t m
  donor0 : ∀ x, 0 ≤ donor x

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

def frame : Large.Direct.Frame :=
  ⟨g.first,g.early,!(w.dir g.first.val),w.sibling g.first.val⟩

def layout : Layout ι where
  atSite i := w.site (g.request i).role (g.request i).coord (g.request i).limit
  first := g.first
  markers := g.markers
  coeff := g.coeff
  donor := g.donor
  coeff0 := g.coeff0
  donor0 := g.donor0

omit [Fintype ι] in
theorem realizes (i : ι) : w.Realizes g.first ((g.layout w).atSite i) :=
  w.realizes_site (g.request i).limit (g.request i).valid

omit [Fintype ι] in
theorem allowed (i : ι) : (g.frame w).Allowed ((g.layout w).atSite i) := by
  intro eq
  unfold Large.Direct.Frame.residue
  rw [eq]
  exact w.offset_ten g.early (g.realizes w i) eq

theorem destinations (D : Finset Slot) : (g.frame w).Destinations (g.layout w) D :=
  fun _ _ i _ => g.allowed w i

def indexed (i : ι) (a : Arc) : Prop :=
  (g.request i).role = .first g.first ⟨a.1.val,by omega⟩ ∧ (g.request i).coord = a.2.val

omit [Fintype ι] in
theorem show_arc {i : ι} {a : Arc} (h : g.indexed i a) :
    (g.frame w).Shows ((g.layout w).atSite i) a := by
  refine ⟨h.1,?_⟩
  change Geometry.same (Geometry.orient (!(w.dir g.first.val)) (w.sibling g.first.val)
    (w.position (g.request i).role (g.request i).coord).val a.1.val) (1024+a.2.val)
  rw [h.1,h.2]
  exact w.first_point g.first ⟨a.1.val,by omega⟩ a.2.val

omit [Fintype ι] in
theorem represent {x : ι → Arc} {m : Finset ι} (indexed : ∀ i ∈ m, g.indexed i (x i))
    (inj : Set.InjOn x m) (minimal : Minimal (m.image x)) :
    (g.frame w).Represents (g.layout w) x m :=
  ⟨fun i hi => g.show_arc w (indexed i hi),inj,minimal⟩

#print axioms destinations
#print axioms represent
end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
