import Uniform2752InteriorBandSieveFast

/-!
The one-pass running maximum `bestRows` is the reference `bestAt` at every row, when the
entries are in decreasing gap order and the rows in decreasing `low` order.
-/

namespace Uniform2752InteriorBandSieveFast
open Uniform2752InteriorBandSieveUpperRef

theorem filter_eq_takeWhile (low : Nat) : ∀ (R : List (Nat × Tail)),
    R.Pairwise (fun a b => b.1 ≤ a.1) →
    R.filter (fun e => decide (low ≤ e.1)) = R.takeWhile (fun e => decide (low ≤ e.1))
  | [], _ => rfl
  | e :: R, h => by
    rw [List.pairwise_cons] at h
    by_cases he : low ≤ e.1
    · rw [List.filter_cons_of_pos (by simpa using he), List.takeWhile_cons_of_pos (by simpa using he),
        filter_eq_takeWhile low R h.2]
    · rw [List.filter_cons_of_neg (by simpa using he), List.takeWhile_cons_of_neg (by simpa using he)]
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have := h.1 x hx
      simp only [decide_eq_true_eq]
      omega

theorem mem_tw {p : Nat × Tail → Bool} : ∀ {l : List (Nat × Tail)} {x : Nat × Tail},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact mem_tw h
    · rw [List.takeWhile_cons_of_neg ha] at h
      simp at h

theorem filter_all {p : Nat × Tail → Bool} : ∀ (C : List (Nat × Tail)), (∀ e ∈ C, p e = true) →
    C.filter p = C
  | [], _ => rfl
  | e :: C, h => by
    rw [List.filter_cons_of_pos (h e (List.mem_cons_self ..)),
      filter_all C (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem bestRows_spec (i n : Nat) : ∀ (rows : List (Nat × List (Nat × Nat))) (C R : List (Nat × Tail)),
    R.Pairwise (fun a b => b.1 ≤ a.1) → rows.Pairwise (fun a b => b.1 ≤ a.1) →
    (∀ e ∈ C, ∀ row ∈ rows, row.1 ≤ e.1) →
    bestRows i R (C.foldl (fun a e => vmax a (levels i e.2)) (List.replicate n 0)) rows =
      rows.map fun row => (bestAt i (C ++ R) row.1 n, row.2)
  | [], _, _, _, _, _ => rfl
  | (low, ser) :: rows, C, R, hR, hrows, hC => by
    rw [List.pairwise_cons] at hrows
    unfold bestRows
    simp only [List.map_cons]
    have hC' : ∀ e ∈ C, decide (low ≤ e.1) = true := fun e he => by
      simpa using hC e he (low, ser) (List.mem_cons_self ..)
    have head : (R.takeWhile fun e => decide (low ≤ e.1)).foldl (fun a e => vmax a (levels i e.2))
        (C.foldl (fun a e => vmax a (levels i e.2)) (List.replicate n 0)) = bestAt i (C ++ R) low n := by
      unfold bestAt
      rw [List.filter_append, filter_all C hC', filter_eq_takeWhile low R hR, List.foldl_append]
    have tail := bestRows_spec i n rows (C ++ R.takeWhile fun e => decide (low ≤ e.1))
      (R.dropWhile fun e => decide (low ≤ e.1))
      (hR.sublist (List.dropWhile_suffix _).sublist) hrows.2 (by
        intro e he row hrow
        rcases List.mem_append.mp he with h | h
        · exact hC e h row (List.mem_cons_of_mem _ hrow)
        · have a := mem_tw (p := fun e => decide (low ≤ e.1)) h
          have b := hrows.1 row hrow
          simp only [decide_eq_true_eq] at a
          exact Nat.le_trans b a)
    rw [List.append_assoc, List.takeWhile_append_dropWhile, List.foldl_append] at tail
    rw [tail, head]

#print axioms bestRows_spec
end Uniform2752InteriorBandSieveFast
