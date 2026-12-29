import Mathlib

/-! The large marker intervals in units of four depth-nine cells.
The enumeration uses the previous right endpoint and the penultimate
one. A private cell forces both strict tests, including at ties. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false

abbrev Arc := Fin 6 × Fin 33

def arcs : Finset Arc := univ.filter fun x => x.2.val ≤ 2^x.1.val

def lo (x : Arc) := (2*x.2.val - 1) * 2^(6-x.1.val)
def hi (x : Arc) := min 128 ((2*x.2.val + 1) * 2^(6-x.1.val))

def cells (x : Arc) := Ico (lo x) (hi x)
def covered (S : Finset Arc) := S.biUnion cells

def Minimal (S : Finset Arc) : Prop :=
  ∀ x ∈ S, ∃ z ∈ cells x, ∀ y ∈ S, z ∈ cells y → x = y

def SingleZero (S : Finset Arc) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 = 0 → y.1 = 0 → x = y

theorem minimal_exists (pool : Finset Arc) :
    ∃ S ⊆ pool, covered S = covered pool ∧ Minimal S := by
  let F := pool.powerset.filter fun S => covered S = covered pool
  obtain ⟨S,mem,best⟩ := F.exists_min_image Finset.card ⟨pool,by simp [F]⟩
  obtain ⟨sub,eq⟩ := mem_filter.mp mem
  refine ⟨S,mem_powerset.mp sub,eq,?_⟩
  intro x hx
  by_contra! bad
  have keep : covered (S.erase x) = covered S := by
    ext z
    simp only [covered,mem_biUnion,mem_erase]
    constructor
    · rintro ⟨y,⟨_,hy⟩,hz⟩
      exact ⟨y,hy,hz⟩
    · rintro ⟨y,hy,hz⟩
      by_cases h : y = x
      · subst y
        obtain ⟨w,hw,hz',ne⟩ := bad z hz
        exact ⟨w,⟨ne.symm,hw⟩,hz'⟩
      · exact ⟨y,⟨h,hy⟩,hz⟩
  have small := best (S.erase x) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),keep.trans eq⟩)
  exact (card_erase_lt_of_mem hx).not_ge small

variable {S : Finset Arc} {x y z : Arc}

theorem Minimal.strict (h : Minimal S) (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) (le : lo x ≤ lo y) : lo x < lo y ∧ hi x < hi y := by
  obtain ⟨a,ha,one⟩ := h x hx
  obtain ⟨b,hb,two⟩ := h y hy
  have ax := mem_Ico.mp ha
  have by' := mem_Ico.mp hb
  have l : ¬ (lo y ≤ a ∧ a < hi y) := fun p => ne (one y hy (mem_Ico.mpr p))
  have r : ¬ (lo x ≤ b ∧ b < hi x) := fun p => ne.symm (two x hx (mem_Ico.mpr p))
  omega

theorem Minimal.skip (h : Minimal S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (l : lo x < lo y) (r : lo y < lo z) : hi x < lo z := by
  obtain ⟨b,hb,one⟩ := h y hy
  have mid := mem_Ico.mp hb
  have right := (h.strict hy hz (by rintro rfl; omega) r.le).2
  have left : ¬ (lo x ≤ b ∧ b < hi x) := by
    intro atx
    have := one x hx (mem_Ico.mpr atx)
    subst x
    omega
  have last : ¬ (lo z ≤ b ∧ b < hi z) := by
    intro atz
    have := one z hz (mem_Ico.mpr atz)
    subst z
    omega
  omega

noncomputable def ordered (S : Finset Arc) := S.toList.mergeSort fun x y => decide (lo x ≤ lo y)

theorem mem_ordered : x ∈ ordered S ↔ x ∈ S :=
  (List.mergeSort_perm S.toList _).mem_iff.trans mem_toList

theorem Minimal.sorted (h : Minimal S) :
    (ordered S).Pairwise fun x y => lo x < lo y ∧ hi x < hi y := by
  have nd : (ordered S).Nodup := (List.mergeSort_perm _ _).symm.nodup S.nodup_toList
  have sort : (ordered S).Pairwise fun x y => decide (lo x ≤ lo y) = true :=
    List.pairwise_mergeSort (by simp; intros; omega) (by simp; intros; omega) _
  rw [List.pairwise_iff_get] at sort ⊢
  intro i j ij
  exact h.strict (mem_ordered.mp (List.get_mem _ _)) (mem_ordered.mp (List.get_mem _ _))
    (fun e => ij.ne (List.nodup_iff_injective_get.mp nd e)) (of_decide_eq_true (sort i j ij))

/-- These are the tests made by the large-interval enumeration.
The last condition implies the penultimate-end test on each extension. -/
structure Enumerated (xs : List Arc) : Prop where
  valid : ∀ x ∈ xs, x ∈ arcs
  zero : SingleZero xs.toFinset
  increasing : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y
  prior : ∀ i j k : Fin xs.length, i < j → j < k → hi (xs.get i) < lo (xs.get k)

theorem ordered_set (S : Finset Arc) : (ordered S).toFinset = S := by
  ext x
  rw [List.mem_toFinset, mem_ordered]

theorem Minimal.enumerated (h : Minimal S) (valid : S ⊆ arcs) (zero : SingleZero S) :
    Enumerated (ordered S) := by
  refine ⟨fun _ hx => valid (mem_ordered.mp hx), by rwa [ordered_set],h.sorted,?_⟩
  intro i j k ij jk
  have inc := List.pairwise_iff_get.mp h.sorted
  exact h.skip (mem_ordered.mp (List.get_mem _ _)) (mem_ordered.mp (List.get_mem _ _))
    (mem_ordered.mp (List.get_mem _ _)) (inc i j ij).1 (inc j k jk).1

theorem enumerate (pool : Finset Arc) (valid : pool ⊆ arcs) (zero : SingleZero pool) :
    ∃ xs, Enumerated xs ∧ xs.toFinset ⊆ pool ∧ covered xs.toFinset = covered pool := by
  obtain ⟨T,sub,eq,h⟩ := minimal_exists pool
  have z : SingleZero T := fun x hx y hy => zero x (sub hx) y (sub hy)
  refine ⟨ordered T,h.enumerated (sub.trans valid) z,?_⟩
  rw [ordered_set]
  exact ⟨sub,eq⟩

#print axioms enumerate
#print axioms minimal_exists
#print axioms Minimal.sorted
#print axioms Minimal.skip
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
