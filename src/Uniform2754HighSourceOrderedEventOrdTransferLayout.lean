import Uniform2754HighSourceOrderedEventOrdTransferProjection
import Uniform2754HighSourceOrderedEventOrdTransferLocal

/-! Identify the list of slots at each parent in a disjoint row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

private theorem own_append {ι : Type} [DecidableEq ι] (i : ι) (u v : List (ι × Bool)) :
    ownSlots i (u ++ v) = ownSlots i u ++ ownSlots i v := by
  simp [ownSlots]

private theorem own_block {ι : Type} [DecidableEq ι] (i j : ι) (n : ℕ) (b : Bool) :
    ownSlots i (List.replicate n (j,b)) =
      if j = i then List.replicate n b else [] := by
  induction n with
  | zero => simp [ownSlots]
  | succ n ih =>
    by_cases h : j = i <;> simp [ownSlots,List.replicate_succ,h] at ih ⊢

private theorem own_many {ι : Type} [DecidableEq ι] (i : ι) (u : List ι)
    (hu : u.Nodup) (n : ι → ℕ) (b : Bool) :
    ownSlots i (u.flatMap fun j => List.replicate (n j) (j,b)) =
      if i ∈ u then List.replicate (n i) b else [] := by
  induction u with
  | nil => simp [ownSlots]
  | cons j u ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hu
    rw [List.flatMap_cons,own_append,own_block,ih ht]
    by_cases h : j = i
    · subst j; simp [hn]
    · simp [h,Ne.symm h]

private theorem own_single {ι : Type} [DecidableEq ι] (i : ι) (s : Finset ι) :
    ownSlots i (s.toList.map fun j => (j,false)) = if i ∈ s then [false] else [] := by
  have eq (u : List ι) : (u.flatMap fun j => [(j,false)]) = u.map fun j => (j,false) := by
    induction u with
    | nil => rfl
    | cons j u ih => simp [ih]
  simpa [eq] using own_many i s.toList s.nodup_toList (fun _ => 1) false

structure Separated (s : Slice) (x : RequestRow) : Prop where
  root : ∀ i ∈ s, i ∉ x.marks
  zero : ∀ i, i ∈ s ∨ i ∈ x.marks → x.hidden i = 0

def supplyOf (s : Slice) (x : RequestRow) (i : Site) : Supply :=
  if i ∈ s ∨ i ∈ x.marks then .single else if x.hidden i = 0 then .vacant else .hidden

def beyond (x : RequestRow) (i : Site) := x.hidden i - 1

theorem row_matches {s : Slice} {x : RequestRow} (h : Separated s x) :
    MatchesSlots (slots s x) (supplyOf s x) (beyond x) := by
  apply matches_of_types
  intro i
  rw [slots,own_append,own_append,own_single,own_single,
      own_many _ _ (nodup_toList _) x.hidden true]
  by_cases hr : i ∈ s
  · simp [supplyOf,hr,h.root i hr,h.zero i (Or.inl hr),slotTypes]
  by_cases hm : i ∈ x.marks
  · simp [supplyOf,hr,hm,h.zero i (Or.inr hm),slotTypes]
  by_cases hz : x.hidden i = 0
  · simp [supplyOf,hr,hm,hz,slotTypes]
  simp [supplyOf,hr,hm,hz,slotTypes,beyond,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)]

#print axioms row_matches
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
