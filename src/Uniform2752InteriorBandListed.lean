import Uniform2752InteriorBandEnumeration
import Uniform2752InteriorBandRuns
import Uniform2752InteriorBandSiteOrder
import Uniform2752InteriorBandFrequency
import Uniform2752InteriorBandOnto

/-! Every nonzero small-support term is listed with its actual
word mass. Counts characterize its weight multiset. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandTariff
open scoped Classical
set_option autoImplicit false

variable {X : Type} (w : X → ℕ) (S : Finset X)

def represents (J : List ℕ) := ∀ b, J.count b = (S.filter fun y => w y = b).card

theorem listed (d : ℕ) (le : S.card ≤ d)
    (pool : ∀ x ∈ S, w x ∈ [1,2,4,8,16,32])
    (fits : ∀ b, (S.filter fun y => w y = b).card ≤ W b)
    (pos : 0 < mass w d S) :
    ∃ J, represents w S J ∧ (J,mass w d S) ∈ small d := by
  rcases eq_empty_or_nonempty S with rfl|ne
  · have e := inclusion w d ∅
    cases d with
    | zero =>
      simp at e
      exact ⟨[],by simp [represents],by simp [small,show mass w 0 ∅ = 1 by omega]⟩
    | succ d =>
      simp at e
      omega
  obtain ⟨x,inj,eq,sorted⟩ := sorted_index w S ne
  let J := (List.range S.card).map (w ∘ x)
  have rep : represents w S J := by
    intro b
    exact (frequency w S.card x inj b).trans (by rw [eq])
  have len : J.length = S.card := by simp [J]
  have massEq := onto_mass w d S.card x inj
  rw [eq] at massEq
  refine ⟨J,rep,?_⟩
  rw [← massEq]
  refine Loop.small_mem sorted ?_ (by rw [len]; exact card_pos.mpr ne) (by rw [len]; exact le) ?_
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    apply pool (x i)
    exact eq.subset (mem_image_of_mem _ (mem_range.mpr (List.mem_range.mp hi)))
  intro p hp
  exact (Loop.run_count J p hp).trans ((rep p.1).le.trans (fits p.1))

theorem combine {B : Finset X} {J L : List ℕ}
    (a : represents w S J) (b : represents w B L) (sep : Disjoint S B) :
    represents w (S ∪ B) (J ++ L) := by
  intro r
  rw [List.count_append,filter_union,card_union_of_disjoint
    (sep.mono (filter_subset _ _) (filter_subset _ _)),a r,b r]

theorem same_class {r : ℕ} (h : ∀ x ∈ S, w x = r) :
    represents w S (List.replicate S.card r) := by
  intro b
  by_cases e : r = b
  · subst b
    rw [filter_true_of_mem (fun x hx => h x hx)]
    simp
  have empty : (S.filter fun y => w y = b) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => e
      ((h x (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2)
  rw [empty,card_empty]
  simp [List.count_replicate,e]

#print axioms listed
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
