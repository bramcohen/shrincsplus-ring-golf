import HeavyHeadCaps2752

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
namespace View
variable {X : Type} (f : View) (tr : Bool) (L : X → Site) (x : X → Arc)
  (a : X → ℚ) (S : Finset X)

def premium (tr : Bool) (u : Arc) := if tr then (1 : ℚ) else surcharge u

structure DirectSites : Prop where
  showsSite : ∀ i ∈ S, f.Shows (L i) (x i)
  unique : Set.InjOn x S
  minimal : Minimal (S.image x)
  sub : S.image x ⊆ pool tr
  discount : ∀ i ∈ S, a i = premium tr (x i)

variable {f tr L x a S}

theorem DirectSites.bound (h : f.DirectSites tr L x a S) (b : Site)
    (ok : f.Allowed b) :
    (∑ i ∈ S, excess (L i) b / a i) ≤ f.directPart tr b := by
  let T := S.filter fun i => excess (L i) b ≠ 0
  have sub : T ⊆ S := filter_subset _ _
  have inc := image_mono (f := x) sub
  have cut : (∑ i ∈ T, excess (L i) b / a i) = ∑ i ∈ S, excess (L i) b / a i := by
    apply sum_subset sub
    intro i hi out
    have zero : excess (L i) b = 0 := not_ne_iff.mp (fun nz => out (mem_filter.mpr ⟨hi,nz⟩))
    rw [zero,zero_div]
  rw [← cut]
  by_cases ne : T.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have win := ((h.showsSite i (sub hi)).edge (mem_filter.mp hi).2).1
    have hit : ∀ u ∈ T.image x, Hit (f.offset b) (f.residue b) u := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact ((h.showsSite j (sub hj)).edge (mem_filter.mp hj).2).2.1
    apply le_trans _ (f.table tr b ok win (h.minimal.subset inc) (inc.trans h.sub) hit)
    rw [sum_image (h.unique.mono (show (T : Set X) ⊆ S from sub))]
    refine le_of_eq (sum_congr rfl fun j hj => ?_)
    rw [((h.showsSite j (sub hj)).edge (mem_filter.mp hj).2).2.2,h.discount j (sub hj)]
    cases tr <;> simp [premium,cost,price]
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
  exact f.direct_nn tr b
end View

end Late
#print axioms Late.View.DirectSites.bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
