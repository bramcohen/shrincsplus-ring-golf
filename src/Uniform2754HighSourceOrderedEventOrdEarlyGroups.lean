import Uniform2754HighSourceOrderedEventOrdEarlyTerminal
import Uniform2754HighSourceOrderedEventOrdEarlyForest

/-! At date 13 the count of eligible occurrences is the flag itself.
Ineligible terminal occurrences are all zero, including at sites
without a flag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
open Finset RunChain ForestMass ForestJoint Choice Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {R : ℕ → Slice} {E : Field} {A W : Finset Pin} {l : List Arm} {zs : List Shape}

theorem forest_final (hd : ∀ a ∈ l, a.departure + a.depth ≤ 13) (hz : zs ∈ routes l) :
    ∀ a ∈ forest R W l zs, Row.final a := by
  induction l generalizing zs with
  | nil => simp [forest]
  | cons a l ih =>
    obtain ⟨⟨z,ys⟩,hm,rfl⟩ := mem_map.mp hz
    obtain ⟨ht,hy⟩ := mem_product.mp hm
    intro b hb
    change b ∈ Row.rows R W a.depth a.departure a.parent a.child z ++ forest R W l ys at hb
    rcases List.mem_append.mp hb with h | h
    · exact Row.final_rows (hd a (List.mem_cons_self ..)) ht b h
    exact ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)) hy b h

def eligible (R : ℕ → Slice) (a : Row) : Prop :=
  a.parent ∈ R a.t ∨ ∀ y, a.child ∈ kids {y} → y ∉ R a.t

def group (R : ℕ → Slice) (p : Pin) (xs : List Row) :=
  xs.filter fun a => decide (a.pin = p ∧ eligible R a)

theorem group_count (p : Pin) (xs : List Row)
    (he : ∀ a ∈ xs, a.pin = p → a.used → eligible R a) :
    ((group R p xs).map fun a => a.used.toNat).sum = useCount p xs := by
  induction xs with
  | nil => simp [group,useCount]
  | cons a xs ih =>
    have h := ih fun y hy => he y (List.mem_cons_of_mem _ hy)
    have ha := he a (List.mem_cons_self ..)
    unfold group useCount at h ⊢
    simp at h
    by_cases hp : a.pin = p
    · cases hu : a.used
      · by_cases hg : eligible R a <;> simp [hp,hg,hu,h]
      simp [hp,ha hp hu,hu,h]
    simp [hp,h]

theorem terminal_count {S : Slice} (ha : A ⊆ W) (hz : zs ∈ routes (arms R S))
    (hc : Choice.score A (outcome R E A (arms R S) zs) ≠ 0)
    (p : Pin) (ht : p.1 = 13) :
    let xs := forest R W (arms R S) zs
    (∀ a ∈ xs, a.pin = p → a.used → eligible R a) ∧
    ((group R p xs).map fun a => a.used.toNat).sum = if p ∈ A then 1 else 0 := by
  let xs := forest R W (arms R S) zs
  obtain ⟨ho,_,hn⟩ := forest_score ha hz hc
  have hf : ∀ a ∈ xs, Row.final a := forest_final (fun _ h => depth_bound h) hz
  have hm (a : Row) (h : a ∈ xs) (he : a.pin = p) (hu : a.used) : a.pin ∈ A :=
    Row.final_flag (hf a h) (ho a h) (he.symm ▸ ht) hu
  have hel (a : Row) (h : a ∈ xs) (he : a.pin = p) (hu : a.used) : eligible R a :=
    (ho a h).2 hu (hm a h he hu)
  refine ⟨hel,?_⟩
  rw [group_count p xs hel]
  split
  · exact hn p (by assumption)
  rename_i hp
  unfold useCount
  apply List.sum_eq_zero
  intro i hi
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp hi
  split
  · rename_i e
    exact False.elim (hp (e.1 ▸ hm a h e.1 e.2))
  rfl

#print axioms terminal_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
