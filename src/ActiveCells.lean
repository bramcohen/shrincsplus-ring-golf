import Background
namespace Short2755.Primary.Grid.Join.Measure
open Windows Credit Coverage Shared ShrincsGolfCandidate.CodeW
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
noncomputable section
open scoped Classical

-- One atom is an ordered helper list. Repetitions retain their weight.
def hit (U : ℕ) {q : ℕ} (H : Fin q → Choice) :=
  umean Choice (fun t => if Whole2049.full U (Set.range H) t then (1:ℚ) else 0)

def amount (k : ℕ) {q : ℕ} (H : Fin q → Choice) :=
  scale * ((slot k : ℚ)/Zm) * hit (16*2^k) H

theorem amount_nn (k : ℕ) {q : ℕ} (H : Fin q → Choice) : 0 ≤ amount k H := by
  refine mul_nonneg (mul_nonneg scale_pos.le (by positivity)) ?_
  unfold hit
  apply umean_nonneg
  intro t
  split <;> norm_num

structure Majorant (k q : ℕ) (H : Fin q → Choice) where
  items : List (Item (slot k) q)
  z : ℚ
  nz : 0 ≤ z
  upper : amount k H ≤ RepairPool.gross (RepairPool.full (items.map Item.pair)) + z

structure Cell where
  k : ℕ
  q : ℕ
  ok : eligible (slot k) q
  weight : ℚ
  nonneg : 0 ≤ weight
  bound : ∀ H : Fin q → Choice, Majorant k q H

def Cell.atom (c : Cell) (H : Fin c.q → Choice) : Entry :=
  ⟨slot c.k, c.q, c.ok, (c.bound H).items,
   c.weight / Fintype.card (Fin c.q → Choice),
   div_nonneg c.nonneg (by positivity), (c.bound H).z, (c.bound H).nz,
   amount c.k H, amount_nn c.k H, (c.bound H).upper⟩

def Cell.entries (c : Cell) := (Finset.univ : Finset (Fin c.q → Choice)).toList.map c.atom

theorem weighted {α : Type} [Fintype α] (p : ℚ) (f : α → ℚ) :
    ((Finset.univ : Finset α).toList.map (fun i => p / Fintype.card α * f i)).sum =
      p * umean α f := by
  rw [Finset.sum_map_toList]
  unfold umean
  rw [← Finset.mul_sum]
  ring

theorem cellIdentities (c : Cell) :
    mean c.entries = c.weight * umean (Fin c.q → Choice) (amount c.k) ∧
    excess c.entries = c.weight * umean (Fin c.q → Choice)
      (fun H => amount c.k H - clip (amount c.k H)) ∧
    square c.entries = c.weight * umean (Fin c.q → Choice)
      (fun H => clip (amount c.k H) ^ 2) := by
  simp only [mean, excess, square, Cell.entries, List.map_map, Function.comp_def,
    Entry.excess, Entry.square, Cell.atom]
  exact ⟨weighted _ _,weighted _ _,weighted _ _⟩

def entries (cs : List Cell) := cs.flatMap Cell.entries

theorem firstMoment (cs : List Cell) :
    mean (entries cs) = (cs.map fun c => c.weight * umean (Fin c.q → Choice) (amount c.k)).sum := by
  induction cs with
  | nil => simp [mean,entries]
  | cons c cs ih =>
    have h := (cellIdentities c).1
    simp only [mean,entries,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [h,ih]

-- A ceiling on each cell can now be used without supplying any raw active
-- moment inequalities independently.
def fromCells {w : Row} {r : Raw} (b : Inactive w r)
    (cs : List Cell) (z : ℚ) (hz : 0 ≤ z) (cap : Cell → ℚ)
    (localBound : ∀ c ∈ cs, umean (Fin c.q → Choice) (amount c.k) ≤ cap c)
    (fits : (cs.map fun c => c.weight * cap c).sum + z ≤ Flex.ratio * (part true w).m) :
    Witness w (pool r (entries cs) z) := by
  apply witness b _ _ hz
  rw [firstMoment]
  refine le_trans (add_le_add ?_ le_rfl) fits
  clear fits
  induction cs with
  | nil => simp
  | cons c cs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (localBound c (by simp)) c.nonneg)
      (ih (fun x hx => localBound x (List.mem_cons_of_mem _ hx)))

#print axioms cellIdentities
#print axioms fromCells
end
end Short2755.Primary.Grid.Join.Measure
