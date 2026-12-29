import Uniform2752InteriorBandNumbered

/-! The rank deductions at the first slot can follow the time
order of the assignment. All small sites follow all large sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

variable {g : Family ι} {J : Finset ι} {n : ℕ} {x : ι → Arc}
  {a : Small.FirstLists ι J x n}

theorem Encoded.earlier (h : g.Encoded a) {rank : ι → ℕ} (tag : a.enc.Ranked rank)
    (bd : ∀ S ∈ a.sets, (a.fixed S).card ≤ n)
    (fixed : ∀ S ∈ a.sets, Set.BijOn rank (a.fixed S) (range (a.fixed S).card))
    (sorted : ∀ S ∈ a.sets, ∀ i ∈ a.fixed S, ∀ j ∈ a.fixed S,
      (x i).1.val < (x j).1.val → rank i < rank j) :
    ∀ m ∈ (g.layout w).model.Mon g.first, ∀ i ∈ m, ∀ j ∈ m,
      ((g.layout w).atSite i).role.date < ((g.layout w).atSite j).role.date → rank i < rank j := by
  rw [h.mon_eq w]
  intro m hm
  obtain ⟨S,hS,p,hp,rfl⟩ := a.cover hm
  let day := fun i => ((g.layout w).atSite i).role.date
  let q := a.enc.index (a.len S) (a.fixed S) p
  have big (i : ι) (hi : i ∈ a.fixed S) :
      day i = g.first.val + 1 + (x i).1.val ∧ rank i < (a.fixed S).card := by
    refine ⟨?_,mem_range.mp ((fixed S hS).1 hi)⟩
    change (g.request i).role.date = _
    rw [(h.coords _ (a.sub S hi)).1,Role.date]
  have small (i : Fin (a.k S)) :
      day (q i) = g.first.val + 1 + (6 + (p i).1.val) ∧ (a.fixed S).card ≤ rank (q i) := by
    constructor
    · have role : (g.request (q i)).role = .first g.first (Small.age (p i)) :=
        (h.role _ _ _ _ (a.inside S p hp i)).1
      change (g.request (q i)).role.date = _
      rw [role,Role.date]
      rfl
    unfold q
    rw [a.enc.rank_index _ _ _ tag (bd S hS)]
    omega
  intro i hi j hj lt
  change day i < day j at lt
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · rw [(big i hi).1,(big j hj).1] at lt
    exact sorted S hS i hi j hj (by omega)
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    exact (big i hi).2.trans_le (small t).2
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    change day (q t) < _ at lt
    rw [(small t).1,(big j hj).1] at lt
    omega
  obtain ⟨t,_,rfl⟩ := mem_image.mp hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hj
  change day (q t) < day (q u) at lt
  rw [(small t).1,(small u).1] at lt
  exact a.enc.rank_before (a.len S) p rank tag (bd S hS) (by omega)

#print axioms Encoded.earlier

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
