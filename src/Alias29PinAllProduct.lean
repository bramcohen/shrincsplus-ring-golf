import Alias29ContactsPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
variable {H X Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
def observe (s : Finset H) (f : H → X → Y) (x : H → X) := fun j : ↥s => f j.val (x j.val)
def fiberBox (s : Finset H) (f : H → X → Y) (B : H → Finset X) (z : ↥s → Y) (j : H) :=
  if h : j ∈ s then (B j).filter (fun x => f j x=z ⟨j,h⟩) else B j
theorem subsetMass (s : Finset H) (f : H → X → Y) (B : H → Finset X)
    (M : H → ℚ) (π : ↥s → Y → ℚ)
    (onS : ∀ j : ↥s, ∀ y, (((B j.val).filter (fun x => f j.val x=y)).card:ℚ) ≤ M j.val*π j y)
    (offS : ∀ j ∉ s, ((B j).card:ℚ) ≤ M j)
    (F : (↥s → Y) → ℚ) (nn : ∀ z, 0≤F z) :
    (∑ x ∈ Fintype.piFinset B, F (observe s f x)) ≤
      (∏ j, M j) * ∑ z, (∏ j, π j (z j))*F z := by
  rw [←sum_fiberwise (s:=Fintype.piFinset B) (g:=observe s f),mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc]
  have eq : ((Fintype.piFinset B).filter fun x => observe s f x=z) =
      Fintype.piFinset (fiberBox s f B z) := by
    ext x
    rw [mem_filter,Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · rintro ⟨b,e⟩ j
      rw [fiberBox]
      split
      · rename_i h
        exact mem_filter.mpr ⟨b j,congrFun e ⟨j,h⟩⟩
      exact b j
    intro m
    constructor
    · intro j
      have k := m j
      rw [fiberBox] at k
      split at k
      · exact (mem_filter.mp k).1
      exact k
    funext j
    have k := m j.val
    rw [fiberBox,dif_pos j.property] at k
    exact (mem_filter.mp k).2
  have k : (∑ x ∈ (Fintype.piFinset B).filter (fun x => observe s f x=z), F (observe s f x)) =
      ∑ _x ∈ (Fintype.piFinset B).filter (fun x => observe s f x=z), F z :=
    sum_congr rfl fun _ hx => congrArg F (mem_filter.mp hx).2
  rw [k,eq,sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_right _ (nn z)
  let ν := fun j => if h : j ∈ s then π ⟨j,h⟩ (z ⟨j,h⟩) else 1
  have q : (∏ j, ν j) = ∏ j, π j (z j) := by
    rw [←prod_subset (subset_univ s) (show ∀ j ∈ univ, j ∉ s → ν j=1 from
      fun j _ hj => dif_neg hj),prod_subtype s (fun _ => Iff.rfl)]
    apply prod_congr rfl
    intro j _
    exact dif_pos j.property
  rw [←q,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro j _
  by_cases h : j ∈ s
  · rw [fiberBox,dif_pos h,show ν j=π ⟨j,h⟩ (z ⟨j,h⟩) from dif_pos h]
    exact onS ⟨j,h⟩ _
  rw [fiberBox,dif_neg h,show ν j=1 from dif_neg h,mul_one]
  exact offS j h
#print axioms subsetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
-- probe orig032 1231
