import Alias29ColumnFamilyWords
/- Adapted from S2795/BudVSkip and the 2758 Match/BudCode. -/
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
namespace Bud
open Counts
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
theorem skipOK_iff (l : Nat) (v : List Nat) : skipOK l v = true ↔ v.count (htW l - 1) ≤ 2 ∧ Fold.FoldOK l v := by
  unfold skipOK startsOf; exact decide_eq_true_iff

/-! ### Words that the signer takes

`Match2769.rule_counts`: the words with at most 2 largest digits, without those failing `FoldOK` (staggered 3-chain cyclic folding). -/

def foldBad (m d0 d1 d2 : Nat) : Bool :=
  !((3 ≤ d0 || m - 3 ≤ d2 || m ≤ d1) && (3 ≤ d1 || 6 ≤ d0 || m ≤ d2) && (m - 6 ≤ d2 || m - 3 ≤ d1 || m ≤ d0))

theorem foldBad_lt {m d0 d1 d2 : Nat} (hm : 6 ≤ m) (h : foldBad m d0 d1 d2 = true) : d0 < m ∧ d1 < m ∧ d2 < m := by
  unfold foldBad at h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  omega

def badCnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 => ((List.range m).map fun d1 =>
    if d0 + d1 ≤ a ∧ a - d0 - d1 < m ∧ foldBad m d0 d1 (a - d0 - d1) = true then 1 else 0).sum).sum

/-- `foldRow`: bad 3-chain triples convolved with `cntRow u V k`. -/
def foldRow (m u V k : Nat) : Nat :=
  ((List.range (3 * m)).map fun a => if a ≤ V then badCnt m a * (cntRow u V k).getD (V - a) 0 else 0).sum

private theorem list_range_sum (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]

theorem badCnt_eq (m a : Nat) : badCnt m a =
    ((Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + p.2 ≤ a ∧ a - p.1 - p.2 < m ∧ foldBad m p.1 p.2 (a - p.1 - p.2) = true).card := by
  unfold badCnt
  rw [list_range_sum]
  simp only [list_range_sum, Finset.card_filter, Finset.sum_product]

theorem badCnt_zero {m a : Nat} (h : 3 * m ≤ a) : badCnt m a = 0 := by
  rw [badCnt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  omega

theorem card_badCnt (m a : Nat) :
    ((wF m 3 a).filter fun q => foldBad m (q.getD 0 0) (q.getD 1 0) (q.getD 2 0) = true).card = badCnt m a := by
  rw [badCnt_eq]
  refine Finset.card_bij' (fun q _ => (q.getD 0 0, q.getD 1 0)) (fun p _ => [p.1, p.2, a - p.1 - p.2]) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, mem_wF, HalfOK, Finset.mem_product, Finset.mem_range] at hq ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
    rcases q with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
    simp only [List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ] at h3 h4 ⊢
    have a0 := h2 d0 (by simp); have a1 := h2 d1 (by simp); have a2 := h2 d2 (by simp)
    refine ⟨⟨a0, a1⟩, by omega, by omega, ?_⟩
    rwa [show a - d0 - d1 = d2 by omega]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_wF, HalfOK] at hp ⊢
    obtain ⟨⟨h0, h1⟩, h2, h3, h4⟩ := hp
    refine ⟨⟨rfl, fun d hd => ?_, by simp; omega⟩, h4⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · intro q hq
    simp only [Finset.mem_filter, mem_wF, HalfOK] at hq
    obtain ⟨⟨h1, _, h3⟩, _⟩ := hq
    rcases q with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
    simp only [List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, true_and] at h3 ⊢
    omega
  · intro p _; rfl

theorem foldRow_eq {m u : Nat} (hu : 0 < u) (V k : Nat) :
    foldRow m u V k = ∑ a ∈ Finset.range (V + 1), badCnt m a * cntW u k (V - a) := by
  unfold foldRow
  rw [list_range_sum]
  have h1 : ∑ a ∈ Finset.range (3 * m), (if a ≤ V then badCnt m a * (cntRow u V k).getD (V - a) 0 else 0) =
      ∑ a ∈ Finset.range (min (3 * m) (V + 1)), badCnt m a * cntW u k (V - a) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ V := by have := Finset.mem_range.mp ha; omega
      rw [if_pos ha', row_getD hu V k (V - a) (Nat.sub_le _ _)]
    · intro a ha hb
      have : ¬ a ≤ V := by
        have := Finset.mem_range.mp ha
        have : ¬ a < min (3 * m) (V + 1) := fun h => hb (Finset.mem_range.mpr h)
        omega
      rw [if_neg this]
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun a ha hb => ?_
  have : 3 * m ≤ a := by
    have := Finset.mem_range.mp ha
    have : ¬ a < min (3 * m) (V + 1) := fun h => hb (Finset.mem_range.mpr h)
    omega
  rw [badCnt_zero this, Nat.zero_mul]

/-- The sheet's numbers, from rows of `cntW`. -/
theorem skip_rows : ∀ l < 4, Alt131.NS l + ∑ j ∈ Finset.range 3, (Fold.foldA l).choose j * foldRow (Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (Fold.foldA l - j) =
    ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
  decide +kernel


#print axioms skip_rows

end Bud
end Alias29.Images.FieldTree.Sr
