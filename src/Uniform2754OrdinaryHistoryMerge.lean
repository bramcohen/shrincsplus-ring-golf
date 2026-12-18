import Uniform2754OrdinaryHistorySlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Run} {x : Row H 8}

abbrev Duo (H : Type) := (Plan H × ℚ) × (Plan H × ℚ)

def unionOf (v : Duo H) : Plan H := fun j =>
  match v.1.1 j with
  | some t => some t
  | none => v.2.1 j

def agree (v : Duo H) := subplan v.2.1 (unionOf v)
def payOf (v : Duo H) := v.1.2 * v.2.2

omit [Fintype H] [DecidableEq H] in
theorem meetOf (v : Duo H) (o : Plan H) :
    subplan v.1.1 o ∧ subplan v.2.1 o ↔ agree v ∧ subplan (unionOf v) o := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro j t h
      unfold unionOf
      split
      · rename_i t' ht
        exact (a j t' ht).symm.trans (b j t h)
      exact h
    intro j t h
    unfold unionOf at h
    split at h
    · rename_i t' ht
      exact (a j t' ht).trans h
    exact b j t h
  rintro ⟨a,b⟩
  exact ⟨fun j t h => b j t (by simp [unionOf,h]),fun j t h => b j t (a j t h)⟩

def duos (A B : Menu q z r x) := (A.choices ×ˢ B.choices).filter agree
def pool (s : Finset (Duo H)) (o : Plan H) : Plan H × ℚ :=
  (o,∑ v ∈ s.filter (fun v => unionOf v = o), payOf v)

omit [DecidableEq H] in
theorem aggregate (s : Finset (Duo H)) (F : Plan H → ℚ) :
    (∑ i ∈ (s.image unionOf).image (pool s),i.2 * F i.1) =
    ∑ v ∈ s,payOf v * F (unionOf v) := by
  have inj : Function.Injective (pool s) := fun _ _ h => congrArg Prod.fst h
  rw [sum_image inj.injOn]
  conv_rhs =>
    rw [←sum_fiberwise_of_maps_to (show ∀ v ∈ s,unionOf v ∈ s.image unionOf from
      fun v hv => mem_image_of_mem unionOf hv)]
  apply sum_congr rfl
  intro i _
  simp only [pool,sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]

def mergeMenus (A B : Menu q z r x) : Menu q z r x where
  choices := ((duos A B).image unionOf).image (pool (duos A B))
  low := by
    intro i hi
    obtain ⟨o,_,rfl⟩ := mem_image.mp hi
    apply sum_nonneg
    intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
    exact mul_nonneg (A.low _ ha) (B.low _ hb)
  dark := by
    intro i hi
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
    intro j t h
    change unionOf v j = some t at h
    unfold unionOf at h
    split at h
    · rename_i y hy
      exact A.dark _ ha j y hy
    exact B.dark _ hb j t h
  cover := by
    intro o ho
    refine (one_le_mul_of_one_le_of_one_le (A.cover o ho) (B.cover o ho)).trans_eq ?_
    have h := aggregate (duos A B) (fun i => if subplan i o then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h,duos,sum_filter,sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have m := meetOf (a,b) o
    simp only at m
    unfold payOf
    split_ifs <;> simp_all

#print axioms mergeMenus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
