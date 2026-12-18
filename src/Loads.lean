import ActiveCells
namespace Short2755.Primary.Grid.Join.Measure
open Windows Credit Coverage Shared ShrincsGolfCandidate.CodeW
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
noncomputable section

def layer (i : Fin 31) : ℕ := if i.val < 18 then 0 else 1
def load (i : Fin 31) : ℕ := if i.val < 18 then 10+i.val else 15+(i.val-18)

theorem validLoad (i : Fin 31) : eligible (slot (layer i)) (load i) := by
  by_cases h : i.val < 18 <;> simp [layer, load, eligible, slot,h] <;> omega

theorem loadOnce (k q : ℕ) (h : eligible (slot k) q) :
    ∃! i : Fin 31, layer i = k ∧ load i = q := by
  have small : k = 0 ∨ k = 1 := by
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      cases k with
      | zero => exact .inr rfl
      | succ k => simp [eligible,slot] at h
  rcases small with rfl|rfl
  · simp [eligible,slot] at h
    refine ⟨⟨q-10,by omega⟩, ?_, ?_⟩
    · simp [layer,load,show q-10<18 by omega]; omega
    · intro j hj
      apply Fin.ext
      unfold layer load at hj
      split at hj <;> simp_all
      omega
  · simp [eligible,slot] at h
    refine ⟨⟨q+3,by omega⟩, ?_, ?_⟩
    · simp [layer,load,show ¬q+3<18 by omega]; omega
    · intro j hj
      apply Fin.ext
      unfold layer load at hj
      split at hj <;> simp_all
      omega

structure Family where
  weight : Fin 31 → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  bound : ∀ (i : Fin 31) (H : Fin (load i) → Choice), Majorant (layer i) (load i) H

def Family.cell (f : Family) (i : Fin 31) : Cell :=
  ⟨layer i,load i,validLoad i,f.weight i,f.nonneg i,f.bound i⟩
def Family.cells (f : Family) :=
  (Finset.univ : Finset (Fin 31)).toList.map f.cell
def Family.es (f : Family) := entries f.cells

theorem familyMean (f : Family) :
    mean f.es = ∑ i : Fin 31, f.weight i * umean (Fin (load i) → Choice) (amount (layer i)) := by
  unfold Family.es Family.cells
  rw [firstMoment,List.map_map,Finset.sum_map_toList]
  rfl

def Family.cost (f : Family) (i : Fin 31) (H : Fin (load i) → Choice) :=
  let e := (f.cell i).atom H
  e.baseCost + e.growth + e.supplement

theorem cellCost (f : Family) (i : Fin 31) :
    (((f.cell i).entries).map Entry.charge).sum =
      f.weight i * umean (Fin (load i) → Choice) (f.cost i) := by
  unfold Cell.entries
  rw [List.map_map]
  exact weighted (f.weight i) (f.cost i)

theorem flatten (cs : List Cell) :
    ((entries cs).map Entry.charge).sum =
      (cs.map fun c => (c.entries.map Entry.charge).sum).sum := by
  induction cs with
  | nil => simp [entries]
  | cons c cs ih =>
    simp only [entries,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    exact congrArg (_ + ·) ih

theorem familyCost (f : Family) :
    (f.es.map Entry.charge).sum =
      ∑ i : Fin 31, f.weight i * umean (Fin (load i) → Choice) (f.cost i) := by
  unfold Family.es Family.cells
  rw [flatten,List.map_map,Finset.sum_map_toList]
  exact Finset.sum_congr rfl (fun i _ => cellCost f i)

theorem weightedBound (f : Family) (g : (i : Fin 31) → (Fin (load i) → Choice) → ℚ)
    (cap : Fin 31 → ℚ) (b : ∀ i, umean (Fin (load i) → Choice) (g i) ≤ cap i) :
    ∑ i, f.weight i * umean (Fin (load i) → Choice) (g i) ≤ ∑ i, f.weight i * cap i :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (b i) (f.nonneg i))

theorem familyBounds {w : Row} {r : Raw} (inactive : Inactive w r)
    (f : Family) (z : ℚ) (hz : 0 ≤ z) (m p : Fin 31 → ℚ)
    (meanCell : ∀ i, umean (Fin (load i) → Choice) (amount (layer i)) ≤ m i)
    (payCell : ∀ i, umean (Fin (load i) → Choice) (f.cost i) ≤ p i)
    (meanFit : (∑ i, f.weight i * m i) + z ≤ Flex.ratio * (part true w).m)
    (payFit : (∑ i, f.weight i * p i) + z ≤ Flex.active w) :
    Flex.Bounds w (pool r f.es z) := by
  have hm : mean f.es + z ≤ Flex.ratio * (part true w).m := by
    rw [familyMean]
    exact (add_le_add (weightedBound f (fun i => amount (layer i)) m meanCell) le_rfl).trans meanFit
  apply connect (witness inactive f.es z hz hm)
  rw [witness_es,witness_extra,familyCost]
  exact (add_le_add (weightedBound f f.cost p payCell) le_rfl).trans payFit
#print axioms loadOnce
#print axioms familyMean
#print axioms familyCost
#print axioms familyBounds
end
end Short2755.Primary.Grid.Join.Measure
