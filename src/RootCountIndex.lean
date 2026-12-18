import RootFitsPay
namespace Short2755.Primary.RootGame.CountCert
open Windows Grid.Join.CoverageSplit ShrincsGolfCandidate.CodeW Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem asSum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem flat (l : List ℕ) (f : ℕ × ℕ → ℚ) :
    ((l.flatMap fun k => (List.range 28).map fun r => (k,r+1)).map f).sum =
      (l.map (fun k => ∑ i ∈ range 28, f (k,i+1))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map, asSum]
    rfl

theorem reindex (f : ℕ × ℕ → ℚ) :
    (∑ t : Fin 3, ∑ i ∈ range 28, f (t.val,i+1)) =
      (∑ i : Fin 31, f (layer i,load i)) + ∑ j : Fin 53, f (RootInactive.cell j) := by
  have h := (RootInactive.partition.map f).sum_eq
  rw [List.map_append,List.sum_append,List.map_map,List.map_map,
    ←List.ofFn_eq_map,←List.ofFn_eq_map,List.sum_ofFn,List.sum_ofFn,
    flat,asSum,←Fin.sum_univ_eq_sum_range] at h
  rw [add_comm]
  exact h.symm

def coeff (r : Row) (g : ℚ → ℚ) (z : ℕ × ℕ) :=
  (npos z.1 : ℚ) * @Second.wy (Cap.rowData r) 1 z.1 z.2 / 2^120 *
      umean (Fin z.2 → Choice) (fun H => g (RootPrice.amount z.1 H))

theorem grid (r : Row) (g : ℚ → ℚ) :
    (∑ t : Fin 3, ∑ i ∈ range 28, coeff r g (t.val,i+1)) = RootInactive.both r g := by
  rw [reindex]
  rfl
#print axioms grid
end
end Short2755.Primary.RootGame.CountCert
