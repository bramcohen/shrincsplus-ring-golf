import Uniform2754HighSourceOrbitCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {I X : Type} [DecidableEq I]

def Pays (V : Finset I) (next : Finset I → ℚ) (price : ℚ) :=
  ∃ m : Finset I → ℚ,(∀ S ⊆ V,0 ≤ m S) ∧ 1 ≤ ∑ S∈V.powerset,m S ∧
    ∑ S∈V.powerset,m S*next S ≤ price

variable {V : Finset I} {next : Finset I → ℚ} {price : ℚ}

theorem aggregate (U : Finset X) (choice : X → Finset I) (m : X → ℚ)
    (small : ∀ i∈U,choice i ⊆ V) (nn : ∀ i∈U,0 ≤ m i)
    (enough : 1 ≤ ∑ i∈U,m i) (fee : ∑ i∈U,m i*next (choice i) ≤ price) :
    Pays V next price := by
  let f := fun S => ∑ i∈U with choice i=S,m i
  have mem : ∀ i∈U,choice i∈V.powerset := fun i hi => mem_powerset.mpr (small i hi)
  refine ⟨f,fun _ _ => sum_nonneg fun i hi => nn i (mem_filter.mp hi).1,?_,?_⟩
  · rw [←sum_fiberwise_of_maps_to mem] at enough
    exact enough
  rw [←sum_fiberwise_of_maps_to mem] at fee
  refine le_trans (le_of_eq ?_) fee
  apply sum_congr rfl
  intro S _
  rw [show f S = ∑ i∈U with choice i=S,m i from rfl,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem single {S : Finset I} (sub : S ⊆ V) (pay : next S ≤ price) : Pays V next price := by
  apply aggregate ({()} : Finset Unit) (fun _ => S) (fun _ => 1)
  · exact fun _ _ => sub
  · simp
  · simp
  simpa using pay

theorem fractions (credit : I → ℕ) (target : ℕ) (pos : 0 < target)
    (enough : target ≤ ∑ i∈V,credit i)
    (pay : ∑ i∈V,min 1 ((credit i:ℚ)/target)*next {i} ≤ price) :
    Pays V next price := by
  apply aggregate V (fun i => {i}) (fun i => min 1 ((credit i:ℚ)/target))
  · exact fun _ hi => singleton_subset_iff.mpr hi
  · exact fun _ _ => le_min zero_le_one (by positivity)
  · apply Selection.fractional
    · exact_mod_cast pos
    · exact fun _ _ => by positivity
    exact_mod_cast enough
  exact pay
#print axioms fractions
#print axioms single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
