import Sparse
import ActiveCells
namespace Short2755.Primary.Grid.Join.CoverageSplit
open Windows Credit Coverage ShrincsGolfCandidate.CodeW Finset Shared Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

def route (k : ℕ) (t : Choice) : Pth (16*2^k) :=
  (⟨t.u.val % (16*2^k), Nat.mod_lt _ (by positivity)⟩,fun i => t.lf i.castSucc)

variable (k : ℕ) {q : ℕ} (H : Fin q → Choice)
def value (t : Choice) : ℚ :=
  if Whole2049.full (16*2^k) (Set.range H) t then scale * ((slot k : ℚ)/Zm) else 0

theorem expected : umean Choice (value k H) = Measure.amount k H := by
  unfold value Measure.amount hit umean
  rw [← mul_div_assoc (scale * ((slot k : ℚ)/Zm)), mul_sum]
  apply congrArg (fun x : ℚ => x / (Fintype.card Choice : ℚ))
  apply sum_congr rfl
  intro t _
  by_cases h : Whole2049.full (16*2^k) (Set.range H) t <;> simp [h]

-- A pricing assignment may exclude cases, but cannot delete them.
-- none sends the entire target to the residual. false and true select
-- the direct and additional masses respectively.
variable (classify : Choice → Option Bool)
def selected (p : Pth (16*2^k)) (b : Bool) : ℚ :=
  umean Choice (fun t => if classify t = some b ∧ route k t = p then value k H t else 0)
def remainder : ℚ :=
  umean Choice (fun t => if classify t = none then value k H t else 0)

theorem totalSelected :
    Measure.amount k H = (∑ p, (selected k H classify p false + selected k H classify p true)) +
      remainder k H classify := by
  rw [←expected]
  unfold selected remainder umean
  simp only [←add_div,←sum_div]
  apply congrArg (fun x : ℚ => x / (Fintype.card Choice : ℚ))
  simp only [←sum_add_distrib]
  rw [sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  cases h : classify t with
  | none => simp
  | some b => cases b <;> simp

structure Allocation where
  item : Pth (16*2^k) → Item (slot k) q
  direct : ∀ p, selected k H classify p false ≤ (item p).pair.direct.value
  repairs : ∀ p, selected k H classify p true ≤ (item p).pair.extra.value

def maj (a : Allocation k H classify) : Majorant k q H where
  items := univ.toList.map a.item
  z := remainder k H classify
  nz := by
    apply umean_nonneg
    intro t
    unfold value
    have := scale_pos
    split_ifs <;> positivity
  upper := by
    rw [totalSelected k H classify]
    apply add_le_add _ le_rfl
    simp only [RepairPool.gross,RepairPool.full,List.map_map,Function.comp_def,Finset.sum_map_toList]
    exact sum_le_sum fun p _ => add_le_add (a.direct p) (a.repairs p)

#print axioms expected
#print axioms totalSelected
#print axioms maj
end
end Short2755.Primary.Grid.Join.CoverageSplit
