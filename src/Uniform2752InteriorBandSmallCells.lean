import Mathlib

/-! Depth-nine weights for the three small ages. Endpoints get
zero weight. At fixed age the half-open cells are disjoint. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Marker := Fin 3 × Fin 257

def radius (i : Fin 3) : ℤ := 2^(2-i.val)
def inside (x : Marker) : Prop := 0 < x.2.val ∧ x.2.val < 2^(6+x.1.val)

def segment (x : Marker) : Finset ℤ :=
  Ico ((2*x.2.val-1)*radius x.1) ((2*x.2.val+1)*radius x.1)

def part (G : Finset ℤ) (x : Marker) := if inside x then G ∩ segment x else ∅
def weight (G : Finset ℤ) (x : Marker) : ℚ := (part G x).card

theorem weight_nonneg (G : Finset ℤ) (x : Marker) : 0 ≤ weight G x := Nat.cast_nonneg _

theorem width (G : Finset ℤ) (x : Marker) : (part G x).card ≤ 2^(3-x.1.val) := by
  have sub : part G x ⊆ segment x := by
    unfold part
    split
    · exact inter_subset_right
    exact empty_subset _
  refine le_trans (card_le_card sub) ?_
  rcases x with ⟨i,j⟩
  fin_cases i <;> norm_num [segment,radius,Int.card_Ico] <;> omega

theorem disjoint_parts (G : Finset ℤ) (i : Fin 3) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin 257))) (fun j => part G (i,j)) := by
  intro j _ k _ ne
  apply disjoint_left.mpr
  intro z hj hk
  have extract (x : Marker) (hz : z ∈ part G x) : z ∈ segment x := by
    unfold part at hz
    split at hz
    · exact (mem_inter.mp hz).2
    contradiction
  have a := mem_Ico.mp (extract _ hj)
  have b := mem_Ico.mp (extract _ hk)
  fin_cases i <;> norm_num [radius] at a b <;> omega

theorem weight_sum (G : Finset ℤ) : ∑ x, weight G x ≤ 3 * G.card := by
  have one (i : Fin 3) : ∑ j, weight G (i,j) ≤ (G.card : ℚ) := by
    unfold weight
    rw [← Nat.cast_sum,← card_biUnion (disjoint_parts G i)]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hz
    unfold part at h
    split at h
    · exact (mem_inter.mp h).1
    contradiction
  rw [Fintype.sum_prod_type]
  simpa using sum_le_sum (s := univ) (fun i _ => one i)

#print axioms width
#print axioms weight_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
