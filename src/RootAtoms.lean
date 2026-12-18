import NewRoutes
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootPrice
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 7000000

variable (k : ℕ) {q : ℕ} (H : Fin q → Choice)
def score (t : Choice) : ℚ :=
  if passes (16*2^k) (Set.range H) t then scale * ((slot k : ℚ)/Zm) else 0

theorem nn (t : Choice) : 0 ≤ score k H t := by
  have := scale_pos
  unfold score
  split <;> positivity

def amount := umean Choice (score k H)
variable (classify : Choice → Option Bool)
def selected (p : Pth (16*2^k)) (b : Bool) : ℚ :=
  umean Choice (fun t => if classify t = some b ∧ route k t = p then score k H t else 0)
def remainder : ℚ :=
  umean Choice (fun t => if classify t = none then score k H t else 0)

theorem partition :
    amount k H = (∑ p, (selected k H classify p false + selected k H classify p true)) +
      remainder k H classify := by
  unfold amount selected remainder umean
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

variable (a : Allocation k H classify) (ok : eligible (slot k) q) (w : ℚ) (hw : 0 ≤ w)
include ok hw in
def atom : Entry where
  slot := slot k
  q := q
  ok := ok
  items := univ.toList.map a.item
  weight := w / Fintype.card (Fin q → Choice)
  pos := div_nonneg hw (by positivity)
  residual := remainder k H classify
  valid := by
    apply umean_nonneg
    intro t
    split
    · exact nn k H _
    · exact le_rfl
  observed := amount k H
  nonneg := umean_nonneg (nn k H)
  dominates := by
    rw [partition k H classify]
    apply add_le_add _ le_rfl
    simp only [RepairPool.gross,RepairPool.full,List.map_map,Function.comp_def,Finset.sum_map_toList]
    exact sum_le_sum fun p _ => add_le_add (a.direct p) (a.repairs p)

def labelled : Labelled where
  entry := atom k H classify a ok w hw
  width := 16*2^k
  keys := Finset.univ.toList
  paths := fun p => (a.item p).pair
  unique := Finset.nodup_toList _
  indexed := by
    change ((Finset.univ.toList.map a.item).map Item.pair) = _
    rw [List.map_map]
    rfl
  zero := by simp

#print axioms partition
#print axioms labelled
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootPrice
