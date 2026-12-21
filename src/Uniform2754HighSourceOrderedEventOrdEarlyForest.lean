import Uniform2754HighSourceOrderedEventOrdEarlyRows
import Uniform2754HighSourceOrderedEventOrdEarlyRoutes

/-! Concatenate the rows of a forest. On a nonzero witness, their
product gives its score and each flag selects exactly one occurrence. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace Arm

def forest (R : ℕ → Slice) (W : Finset Pin) : List Arm → List Shape → List Row
  | a::l, z::zs => Row.rows R W a.depth a.departure a.parent a.child z ++ forest R W l zs
  | _, _ => []

variable {R : ℕ → Slice} {E : Field} {A W : Finset Pin} {l : List Arm} {zs : List Shape}

theorem forest_models (ha : A ⊆ W) (hz : zs ∈ routes l)
    (hc : (outcome R E A l zs).cost ≠ 0) :
    Row.models R E A (forest R W l zs) (outcome R E A l zs) := by
  induction l generalizing zs with
  | nil => simp [Row.models,forest,outcome,idle]
  | cons a l ih =>
    obtain ⟨⟨z,ys⟩,hm,rfl⟩ := mem_map.mp hz
    obtain ⟨ht,hy⟩ := mem_product.mp hm
    change (visit R E A z a.departure a.parent a.child).cost *
      (outcome R E A l ys).cost ≠ 0 at hc
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hc
    exact Row.merge (Row.rows_visit ha ht hu) (ih hy hv)

def useCount (p : Pin) (xs : List Row) : ℕ :=
  (xs.map (fun a => if a.pin = p ∧ a.used then (1 : ℕ) else 0)).sum

theorem count_marks {p : Pin} (hp : p ∈ A) (xs : List Row) :
    (xs.flatMap (Row.marks A)).count p = useCount p xs := by
  induction xs with
  | nil => simp [useCount]
  | cons x xs ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    by_cases h : x.pin = p
    · cases hu : x.used <;> simp [useCount,Row.marks,h,hp,hu]
    by_cases hu : x.used ∧ x.pin ∈ A
    · simp [Row.marks,hu,useCount,h]
    simp [Row.marks,hu,useCount,h]

theorem count_one {p : Pin} {xs : List Pin} (h : xs.Nodup) (hp : p ∈ xs) :
    xs.count p = 1 := by
  induction xs with
  | nil => simp at hp
  | cons y xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    by_cases he : y = p
    · subst y
      have hz : xs.count p = 0 := by
        by_contra h
        exact hn (List.count_pos_iff.mp (Nat.pos_of_ne_zero h))
      simp [hz]
    have hm : p ∈ xs := (List.mem_cons.mp hp).resolve_left (Ne.symm he)
    simp [he,ih hd hm]

theorem forest_score (ha : A ⊆ W) (hz : zs ∈ routes l)
    (hc : Choice.score A (outcome R E A l zs) ≠ 0) :
    (∀ a ∈ forest R W l zs, a.ok R A) ∧
    ((forest R W l zs).map (Row.price E)).prod = Choice.score A (outcome R E A l zs) ∧
    ∀ p ∈ A, useCount p (forest R W l zs) = 1 := by
  unfold Choice.score at hc ⊢
  split at hc
  · rename_i h
    rw [if_pos h]
    obtain ⟨ho,he,hm⟩ := forest_models ha hz hc
    refine ⟨ho,he,fun p hp => ?_⟩
    rw [← count_marks hp,hm]
    have hp' : p ∈ (outcome R E A l zs).pins := List.mem_toFinset.mp (h.2.symm ▸ hp)
    exact count_one h.1 hp'
  exact False.elim (hc rfl)

#print axioms forest_score
end Arm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
