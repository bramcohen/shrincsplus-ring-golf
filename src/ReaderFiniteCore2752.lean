import Mathlib

/-! ReaderFiniteCore2752.md. Remove fitting keys before testing a deletion. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior.FiniteCore
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {I K W : Type} [Fintype W]
    (A : Finset I) (edge : I → K → W → Prop) (cap : K → ℚ)

def fits (U : K → W → Prop) : Prop :=
  ∀ k, ((univ.filter (U k)).card : ℚ) ≤ cap k

def hit (U : K → W → Prop) (i : I) : Prop :=
  ∃ k w, edge i k w ∧ U k w

def words (s : Finset I) (k : K) (w : W) : Prop :=
  ∃ i ∈ s, edge i k w

def remove (s : Finset I) (k : K) : Finset I :=
  s.filter fun i => ¬ ∃ w, edge i k w

def extendsOn (s : Finset I) : Prop :=
  ∀ U, fits cap U → ∃ V, fits cap V ∧
    ∀ i ∈ A, i ∉ s ∨ hit edge U i → hit edge V i

theorem remove_key (s : Finset I) (ext : extendsOn A edge cap s)
    (k : K) (small : ((univ.filter (words edge s k)).card : ℚ) ≤ cap k) :
    extendsOn A edge cap (remove edge s k) := by
  intro U valid
  let T := fun (l : K) => if l = k then words edge s l else U l
  have ok : fits cap T := by
    intro l
    by_cases eq : l = k
    · subst l
      simpa only [T, if_pos rfl] using small
    · simpa only [T, if_neg eq] using valid l
  obtain ⟨V,hv,keeps⟩ := ext T ok
  refine ⟨V,hv,?_⟩
  intro i live h
  apply keeps i live
  by_cases inside : i ∈ s
  · right
    by_cases touches : ∃ w, edge i k w
    · obtain ⟨w,e⟩ := touches
      refine ⟨k,w,e,?_⟩
      simp only [T, if_pos rfl]
      exact ⟨i,inside,e⟩
    have old := h.resolve_left (fun no => no (mem_filter.mpr ⟨inside,touches⟩))
    obtain ⟨l,w,e,keep⟩ := old
    have ne : l ≠ k := by
      rintro rfl
      exact touches ⟨w,e⟩
    exact ⟨l,w,e,by simpa only [T,if_neg ne] using keep⟩
  · exact .inl inside

theorem exists_core :
    ∃ s : Finset I, s ⊆ A ∧ extendsOn A edge cap s ∧
      ∀ k w, words edge s k w → cap k < ((univ.filter (words edge s k)).card : ℚ) := by
  let possible := fun n : ℕ => ∃ s : Finset I, s ⊆ A ∧ extendsOn A edge cap s ∧ s.card = n
  have baseCase : ∃ n, possible n := by
    refine ⟨_,A,Subset.rfl,?_,rfl⟩
    intro U valid
    refine ⟨U,valid,?_⟩
    intro i hi h
    exact h.resolve_left (fun no => no hi)
  obtain ⟨s,sub,ext,eq⟩ := Nat.find_spec baseCase
  refine ⟨s,sub,ext,?_⟩
  intro k w witness
  apply lt_of_not_ge
  intro small
  have strict : remove edge s k ⊂ s := by
    refine ⟨filter_subset _ _,?_⟩
    intro incl
    obtain ⟨i,hi,e⟩ := witness
    exact (mem_filter.mp (incl hi)).2 ⟨w,e⟩
  have opt : Nat.find baseCase ≤ (remove edge s k).card :=
    Nat.find_min' baseCase ⟨_,fun _ h => sub (strict.1 h),remove_key A edge cap s ext k small,rfl⟩
  exact (not_lt_of_ge (eq.le.trans opt)) (card_lt_card strict)

theorem cover_iff (s D : Finset I) (sub : s ⊆ A) (ext : extendsOn A edge cap s) :
    (∃ U, fits cap U ∧ ∀ i ∈ A, i ∉ D → hit edge U i) ↔
      ∃ U, fits cap U ∧ ∀ i ∈ s, i ∉ D → hit edge U i := by
  constructor
  · rintro ⟨U,valid,h⟩
    exact ⟨U,valid,fun i hi => h i (sub hi)⟩
  · rintro ⟨U,valid,h⟩
    obtain ⟨V,hv,keep⟩ := ext U valid
    refine ⟨V,hv,?_⟩
    intro i hi paid
    apply keep i hi
    by_cases inside : i ∈ s
    · exact .inr (h i inside paid)
    · exact .inl inside

#print axioms remove_key
#print axioms exists_core
#print axioms cover_iff
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior.FiniteCore
