import Uniform2752InteriorBandFamilySplit
import Uniform2752InteriorBandErase

/-! Restrict the full large-site family to the direct sites.
Their joint surcharge is unchanged by ordered interior deletion. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

variable {J : Finset ι} {x : ι → Arc}

def directSet (J : Finset ι) (x : ι → Arc) :=
  J.filter fun i => ¬ interior (x i)

theorem direct_valid {z : Arc} (hz : z ∈ arcs) (h : ¬ interior z) : z ∈ donors := by
  have hi := (mem_filter.mp hz).2
  refine (donors_iff z).mpr ⟨hz,?_⟩
  unfold Large.interior at h
  unfold far near
  omega

def largeSet (J : Finset ι) (x : ι → Arc) (m : Finset ι) := (m ∩ J).image x

omit [Fintype ι] in
theorem direct_image (m : Finset ι) :
    (m ∩ directSet J x).image x = retained (largeSet J x m) := by
  ext z
  simp only [directSet,retained,largeSet,mem_filter,mem_image,mem_inter]
  constructor
  · rintro ⟨i,⟨hi,hj,hx⟩,rfl⟩
    exact ⟨⟨i,⟨hi,hj⟩,rfl⟩,hx⟩
  rintro ⟨⟨i,⟨hi,hj⟩,rfl⟩,hx⟩
  exact ⟨i,⟨hi,hj,hx⟩,rfl⟩

omit [Fintype ι] in
theorem direct_part (coords : ∀ i ∈ J, g.indexed i (x i))
    (valid : ∀ i ∈ J, x i ∈ arcs)
    (inj : ∀ m ∈ g.markers g.first, Set.InjOn x (↑(m ∩ J) : Set ι))
    (least : ∀ m ∈ g.markers g.first, Minimal (largeSet J x m)) :
    g.DirectPart (directSet J x) x := by
  refine ⟨fun i hi => coords i (mem_filter.mp hi).1,
    fun i hi => direct_valid (valid i (mem_filter.mp hi).1) (mem_filter.mp hi).2,?_,?_⟩
  · intro m hm
    exact (inj m hm).mono fun i hi => mem_inter.mpr
      ⟨(mem_inter.mp hi).1,(mem_filter.mp (mem_inter.mp hi).2).1⟩
  intro m hm
  rw [direct_image]
  exact (least m hm).subset (filter_subset _ _)

def premium (S : Finset Arc) := ∏ z ∈ retained S, surcharge z

theorem premium_preserved (S E : Finset Arc) (inside : ∀ z ∈ E, interior z) :
    premium (S \ E) = premium S := by
  unfold premium
  rw [preserve S inside]

theorem cost_eq (r : ℚ) {m : Finset ι} (inj : Set.InjOn x (↑(m ∩ J) : Set ι)) :
    g.weight w r (directSet J x) x m =
      g.coeff g.first m * Model.falling r 2048 m.card * premium (largeSet J x m) := by
  have sub : m ∩ directSet J x ⊆ m := inter_subset_left
  have same : ∏ i ∈ m ∩ directSet J x, surchargeAt (directSet J x) x i =
      ∏ i ∈ m, surchargeAt (directSet J x) x i := by
    refine prod_subset sub ?_
    intro i hi h
    exact if_neg (fun e => h (mem_inter.mpr ⟨hi,e⟩))
  unfold weight premium
  rw [← same,← direct_image,prod_image]
  · exact congrArg (_ * ·) (prod_congr rfl fun i hi => if_pos (mem_inter.mp hi).2)
  exact inj.mono fun i hi => mem_inter.mpr
    ⟨(mem_inter.mp hi).1,(mem_filter.mp (mem_inter.mp hi).2).1⟩

#print axioms direct_part
#print axioms cost_eq

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
