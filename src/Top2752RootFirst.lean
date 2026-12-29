import Top2752ScanUseModel
import TopCombineSearch

/-!
# The first matching pair at the recovery root

`Aligned` relates the label comparison on the two machine ranges to `agree` on
the corresponding usable entries. Under this relation `rootPick` returns none
exactly when the ranges have no match. A returned pair comes from the first
matching positions in row order. Those positions need not be the only ones
with the same entry indices.
-/

namespace Alias29.U2752.Top.Mem.RootSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopCombine
set_option autoImplicit false

def Aligned (s : MachineState) (H : Heap) : Prop :=
  ∀ i j, i < (H 2).use.length → j < (H 3).use.length →
    (Match s i j ↔ agree 1 (atE (H 2).es ((H 2).use.getD i 0))
      (atE (H 3).es ((H 3).use.getD j 0)) = true)

variable {s : MachineState} {H : Heap} {i j : Nat}

private theorem columns (h : Aligned s H) (hi : i < (H 2).use.length)
    (hj : j ≤ (H 3).use.length) (miss : ∀ k < j, ¬ Match s i k) :
    pairsFrom 1 (H 2).es (H 3).es (H 2).use (H 3).use i 0 =
      pairsFrom 1 (H 2).es (H 3).es (H 2).use (H 3).use i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < (H 3).use.length := hj
    rw [ih lt.le (fun k hk => miss k (by omega))]
    apply pairs_miss lt
    rw [← List.getD_eq_getElem _ 0 lt]
    exact Bool.eq_false_iff.mpr (fun e => miss j (by omega) ((h i j hi lt).mpr e))

private theorem rows (h : Aligned s H) (hi : i < (H 2).use.length)
    (miss : NoRows s i (H 3).use.length) :
    pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use =
      pairsFrom 1 (H 2).es (H 3).es (H 2).use (H 3).use i 0 := by
  induction i with
  | zero => exact pairs_start hi
  | succ i ih =>
    have lt : i < (H 2).use.length := by omega
    rw [ih lt (fun k hk => miss k (by omega)), columns h lt le_rfl (miss i (by omega))]
    exact pairs_row le_rfl hi

theorem first_head (h : Aligned s H)
    (hit : First s (H 2).use.length (H 3).use.length i j) :
    (pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use).head? =
      some ((H 2).use.getD i 0, (H 3).use.getD j 0) := by
  have eq := (h i j hit.left hit.right).mp hit.hit
  rw [List.getD_eq_getElem _ _ hit.right] at eq
  rw [rows h hit.left hit.rows, columns h hit.left hit.right.le hit.cols,
    pairs_hit hit.right eq, List.head?_cons, List.getD_eq_getElem _ _ hit.right]

theorem noRows_iff (h : Aligned s H) :
    NoRows s (H 2).use.length (H 3).use.length ↔
      pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use = [] := by
  constructor
  · intro miss
    cases e : (H 2).use.length with
    | zero => rw [List.eq_nil_of_length_eq_zero e, pairs_nil]
    | succ i =>
      have hi : i < (H 2).use.length := by omega
      rw [rows h hi (fun k hk => miss k (lt_trans hk hi)), columns h hi le_rfl (miss i hi)]
      exact pairs_last le_rfl e.le
  · intro empty
    rcases choose s (H 2).use.length (H 3).use.length with none | ⟨i, j, first⟩
    · exact none
    · have eq := first_head h first
      rw [empty, List.head?_nil] at eq
      contradiction

theorem rootPick_none_iff (h : Aligned s H) :
    rootPick H = none ↔ NoRows s (H 2).use.length (H 3).use.length := by
  rw [rootPick, Option.map_eq_none_iff, List.head?_eq_none_iff, noRows_iff h]

theorem rootPick_some_iff (h : Aligned s H) (p : Tree × Tree) :
    rootPick H = some p ↔
      ∃ i j, First s (H 2).use.length (H 3).use.length i j ∧
        p = (pickH H 9 2 ((H 2).use.getD i 0), pickH H 9 3 ((H 3).use.getD j 0)) := by
  constructor
  · intro eq
    rcases choose s (H 2).use.length (H 3).use.length with none | ⟨i, j, first⟩
    · rw [(rootPick_none_iff h).mpr none] at eq
      contradiction
    · rw [rootPick, first_head h first, Option.map_some] at eq
      exact ⟨i, j, first, (Option.some.inj eq).symm⟩
  · rintro ⟨i, j, first, rfl⟩
    rw [rootPick, first_head h first]
    rfl

#print axioms first_head
#print axioms noRows_iff
#print axioms rootPick_none_iff
#print axioms rootPick_some_iff

end Alias29.U2752.Top.Mem.RootSearch
