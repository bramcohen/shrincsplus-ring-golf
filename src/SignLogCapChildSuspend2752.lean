import SignLogCapDescendant2752

/-! The suspension invariant of docs/reduction/SignLogCapChildInsert2752.md, section
"Suspension invariant", as list facts.

For a join node whose parent has consumed `m > 0` outputs, `t` is the least half-step count
whose discovery has at least `m` pairs (`emitHalfStep`), `n = t − 1` is the suspended step,
and `r = m − |disc n|` counts the pairs of the active batch already emitted, with
`1 ≤ r ≤ |newp n|`. The children have consumed `(t+1)/2` and `t/2` records.

The batch `newp n` pairs one new record with the agreeing records of the opposite prefix in
slot order. `hit_split` locates the `r`-th agreeing record: the opposite prefix splits as
`a ++ x :: b`, and the batch pairs still to emit come exactly from `b`. The scan therefore
resumes at the slot right after `x`; that slot is the physical cursor `CUR` (it may be the
end of the prefix). The split is unique (`hit_split_unique`). -/

namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolfCandidate.Match (disc newp)
set_option autoImplicit false

section Hits
variable {α : Type} (P : α → Bool)

/-- The `r`-th element satisfying `P` (counting from 1) splits the list as `a ++ x :: b`:
`x` satisfies `P`, exactly `r` elements of `a ++ [x]` satisfy it, and the satisfying
elements after `x` are the satisfying elements of the list with the first `r` dropped. -/
theorem hit_split : ∀ (l : List α) (r : ℕ), 0 < r → r ≤ (l.filter P).length →
    ∃ a x b, l = a ++ x :: b ∧ P x = true ∧ ((a ++ [x]).filter P).length = r ∧
      b.filter P = (l.filter P).drop r
  | [], r, pos, le => by simp at le; omega
  | y :: l, r, pos, le => by
    by_cases hy : P y = true
    · rw [List.filter_cons_of_pos hy, List.length_cons] at le
      by_cases one : r = 1
      · subst one
        refine ⟨[], y, l, rfl, hy, ?_, ?_⟩
        · simp [hy]
        · rw [List.filter_cons_of_pos hy]; rfl
      · obtain ⟨a, x, b, eq, hx, cnt, rest⟩ := hit_split l (r-1) (by omega) (by omega)
        refine ⟨y :: a, x, b, by rw [eq]; rfl, hx, ?_, ?_⟩
        · rw [List.cons_append, List.filter_cons_of_pos hy, List.length_cons, cnt]; omega
        · rw [rest, List.filter_cons_of_pos hy]
          obtain ⟨r', rfl⟩ : ∃ r', r = r'+1 := ⟨r-1, by omega⟩
          rfl
    · rw [List.filter_cons_of_neg hy] at le
      obtain ⟨a, x, b, eq, hx, cnt, rest⟩ := hit_split l r pos le
      refine ⟨y :: a, x, b, by rw [eq]; rfl, hx, ?_, ?_⟩
      · rw [List.cons_append, List.filter_cons_of_neg hy, cnt]
      · rw [rest, List.filter_cons_of_neg hy]

/-- The split of `hit_split` is unique. -/
theorem hit_split_unique : ∀ (a a' : List α) (x x' : α) (b b' : List α) (r : ℕ),
    a ++ x :: b = a' ++ x' :: b' → P x = true → P x' = true →
    ((a ++ [x]).filter P).length = r → ((a' ++ [x']).filter P).length = r →
    a = a' ∧ x = x' ∧ b = b'
  | [], [], x, x', b, b', r, eq, _, _, _, _ => by
    simp only [List.nil_append, List.cons.injEq] at eq
    exact ⟨rfl, eq.1, eq.2⟩
  | [], y :: a', x, x', b, b', r, eq, hx, hx', c, c' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp only [List.nil_append, List.filter_cons_of_pos hx, List.filter_nil,
      List.length_singleton] at c
    rw [List.cons_append, List.filter_cons_of_pos hx, List.length_cons] at c'
    have : 0 < ((a' ++ [x']).filter P).length := by
      rw [List.filter_append, List.length_append]
      simp [hx']
    omega
  | y :: a, [], x, x', b, b', r, eq, hx, hx', c, c' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp only [List.nil_append, List.filter_cons_of_pos hx', List.filter_nil,
      List.length_singleton] at c'
    rw [List.cons_append, List.filter_cons_of_pos hx', List.length_cons] at c
    have : 0 < ((a ++ [x]).filter P).length := by
      rw [List.filter_append, List.length_append]
      simp [hx]
    omega
  | y :: a, y' :: a', x, x', b, b', r, eq, hx, hx', c, c' => by
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, eq⟩ := eq
    by_cases hy : P y = true
    · rw [List.cons_append, List.filter_cons_of_pos hy, List.length_cons] at c c'
      obtain ⟨h1, h2, h3⟩ := hit_split_unique a a' x x' b b' (r-1) eq hx hx' (by omega) (by omega)
      exact ⟨by rw [h1], h2, h3⟩
    · rw [List.cons_append, List.filter_cons_of_neg hy] at c c'
      obtain ⟨h1, h2, h3⟩ := hit_split_unique a a' x x' b b' r eq hx hx' c c'
      exact ⟨by rw [h1], h2, h3⟩

end Hits

section Suspend
variable {V W : Type} (agree : V → V → Bool) (xs ys : List V) (newCap : ℕ) (f : V × V → W)

/-- The suspended state at a positive demand `m`: writing `t = emitHalfStep`, the suspended
step `n = t − 1` lies below `stopStep`, the active offset `r = m − |disc n|` satisfies
`1 ≤ r ≤ |newp n|`, the children have consumed `(t+1)/2` and `t/2` records, and the demanded
prefix is the drained batches followed by the first `r` pairs of batch `n`. -/
theorem suspended {m : ℕ}
    (hm : m ≤ (((disc agree xs ys (stopStep xs ys)).take newCap).map f).length) (pos : 0 < m) :
    0 < emitHalfStep agree xs ys m ∧ emitHalfStep agree xs ys m - 1 < stopStep xs ys ∧
    0 < m - (disc agree xs ys (emitHalfStep agree xs ys m - 1)).length ∧
    m - (disc agree xs ys (emitHalfStep agree xs ys m - 1)).length ≤
      (newp agree xs ys (emitHalfStep agree xs ys m - 1)).length ∧
    (emitHalfStep agree xs ys m + 1) / 2 ≤ xs.length ∧
    emitHalfStep agree xs ys m / 2 ≤ ys.length ∧
    (((disc agree xs ys (stopStep xs ys)).take newCap).map f).take m =
      (disc agree xs ys (emitHalfStep agree xs ys m - 1)).map f ++
        ((newp agree xs ys (emitHalfStep agree xs ys m - 1)).take
          (m - (disc agree xs ys (emitHalfStep agree xs ys m - 1)).length)).map f := by
  obtain ⟨-, hx, hy, -, act⟩ := joinNode_lazy_demand_decomp agree xs ys newCap f hm
  obtain ⟨tpos, below, lt, le, split⟩ := act pos
  generalize emitHalfStep agree xs ys m = t at *
  obtain ⟨n, rfl⟩ : ∃ n, t = n+1 := ⟨t-1, by omega⟩
  have step : disc agree xs ys (n+1) = disc agree xs ys n ++ newp agree xs ys n := rfl
  have len := congrArg List.length step
  rw [List.length_append] at len
  simp only [Nat.add_sub_cancel] at *
  exact ⟨tpos, below, by omega, by omega, hx, hy, split⟩

/-- At an even suspended step `n = 2k` the batch pairs `xs[k]` with the agreeing records of
`ys.take k`. Its `r`-th pair splits that prefix at the matching record `x`, and the pairs
after the `r`-th are those from the records after `x`. -/
theorem suspended_even {k r : ℕ} (hk : k < xs.length) (pos : 0 < r)
    (le : r ≤ (newp agree xs ys (2*k)).length) :
    ∃ a x b, ys.take k = a ++ x :: b ∧ agree (xs[k]'hk) x = true ∧
      ((a ++ [x]).filter (agree (xs[k]'hk))).length = r ∧
      ((b.filter (agree (xs[k]'hk))).map fun y => (xs[k]'hk, y)) =
        (newp agree xs ys (2*k)).drop r := by
  rw [newp_even_eq agree xs ys hk, List.length_map] at le
  obtain ⟨a, x, b, eq, hx, cnt, rest⟩ := hit_split (agree (xs[k]'hk)) (ys.take k) r pos le
  refine ⟨a, x, b, eq, hx, cnt, ?_⟩
  rw [newp_even_eq agree xs ys hk, ← List.map_drop, rest]

/-- At an odd suspended step `n = 2k+1` the batch pairs `ys[k]` with the agreeing records of
`xs.take (k+1)`, with the same split. -/
theorem suspended_odd {k r : ℕ} (hk : k < ys.length) (pos : 0 < r)
    (le : r ≤ (newp agree xs ys (2*k+1)).length) :
    ∃ a x b, xs.take (k+1) = a ++ x :: b ∧ agree x (ys[k]'hk) = true ∧
      ((a ++ [x]).filter (fun z => agree z (ys[k]'hk))).length = r ∧
      ((b.filter (fun z => agree z (ys[k]'hk))).map fun z => (z, ys[k]'hk)) =
        (newp agree xs ys (2*k+1)).drop r := by
  rw [newp_odd_eq agree xs ys hk, List.length_map] at le
  obtain ⟨a, x, b, eq, hx, cnt, rest⟩ :=
    hit_split (fun z => agree z (ys[k]'hk)) (xs.take (k+1)) r pos le
  refine ⟨a, x, b, eq, hx, cnt, ?_⟩
  rw [newp_odd_eq agree xs ys hk, ← List.map_drop, rest]

end Suspend

#print axioms hit_split
#print axioms hit_split_unique
#print axioms suspended
#print axioms suspended_even
#print axioms suspended_odd

end Uniform2752.GiveUp.LogRows.Orders
