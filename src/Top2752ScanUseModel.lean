import Top2752Recovery

/-!
# The combine of a join in recovery mode: the model side

Status: proves how `pairsB` and `useB` unfold along the machine's row and column walk; not shown:
the machine side.

Definitions.
* `rowPairs j le re x R`: the entries `y` of `R` whose node agrees with entry `x` at join `j`, as
  pairs `(x, y)`; `pairsB` is `rowPairs` over the rows `L`.
* `pairsFrom j le re L R i k`: the pairs of `pairsB j le re L R` from row `i`, column `k` on.

Statements.
* `pairs_start`: for nonempty `L`, `pairsB` is `pairsFrom` at row 0, column 0.
* `pairs_hit`, `pairs_miss`: at a column `k < |R|`, the rest starts with `(L[i], R[k])` when the
  two agree, and is the rest from column `k + 1` otherwise.
* `pairs_row`, `pairs_last`: past the last column, the rest is the next row's, or empty after the
  last row.
* `findIdx_some`, `findIdx_none`: `findIdx?` from the first hit, or from no hit.
* `useB_reuse`, `useB_new`: one step of `useB` with and without an old entry for the pair.
-/

namespace Alias29.U2752.Top.Mem
set_option autoImplicit false

def rowPairs (j : Nat) (le re : List Ent) (x : Nat) (R : List Nat) : List (Nat × Nat) :=
  (R.filter fun y => agree j (atE le x) (atE re y)).map fun y => (x, y)

def pairsFrom (j : Nat) (le re : List Ent) (L R : List Nat) (i k : Nat) : List (Nat × Nat) :=
  rowPairs j le re (L.getD i 0) (R.drop k) ++ (L.drop (i + 1)).flatMap fun x => rowPairs j le re x R

variable {j : Nat} {le re : List Ent} {L R : List Nat} {i k : Nat}

theorem pairsB_rows : pairsB j le re L R = L.flatMap fun x => rowPairs j le re x R := rfl

theorem pairs_start (h : 0 < L.length) : pairsB j le re L R = pairsFrom j le re L R 0 0 := by
  cases L with
  | nil => simp at h
  | cons x L => simp [pairsB_rows, pairsFrom]

theorem pairs_nil : pairsB j le re [] R = [] := rfl

theorem pairs_hit (hk : k < R.length)
    (ha : agree j (atE le (L.getD i 0)) (atE re R[k]) = true) :
    pairsFrom j le re L R i k = (L.getD i 0, R[k]) :: pairsFrom j le re L R i (k + 1) := by
  simp only [pairsFrom, rowPairs, List.drop_eq_getElem_cons hk, List.filter_cons, ha, if_true,
    List.map_cons, List.cons_append]

theorem pairs_miss (hk : k < R.length)
    (ha : agree j (atE le (L.getD i 0)) (atE re R[k]) = false) :
    pairsFrom j le re L R i k = pairsFrom j le re L R i (k + 1) := by
  simp only [pairsFrom, rowPairs, List.drop_eq_getElem_cons hk, List.filter_cons, ha,
    Bool.false_eq_true, if_false]

theorem pairs_row (hk : R.length ≤ k) (hi : i + 1 < L.length) :
    pairsFrom j le re L R i k = pairsFrom j le re L R (i + 1) 0 := by
  simp only [pairsFrom, rowPairs, List.drop_eq_nil_of_le hk, List.filter_nil, List.map_nil,
    List.nil_append, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.drop_zero,
    List.getD_eq_getElem _ _ hi]

theorem pairs_last (hk : R.length ≤ k) (hi : L.length ≤ i + 1) :
    pairsFrom j le re L R i k = [] := by
  simp only [pairsFrom, rowPairs, List.drop_eq_nil_of_le hk, List.filter_nil, List.map_nil,
    List.nil_append, List.drop_eq_nil_of_le hi, List.flatMap_nil]

theorem findIdx_some {α : Type} (f : α → Bool) :
    ∀ (F : List α) (k : Nat) (hk : k < F.length), f F[k] = true →
      (∀ i (h : i < k), f (F[i]'(by omega)) = false) → F.findIdx? f = some k
  | [], _, hk, _, _ => by simp at hk
  | a :: F, 0, _, hit, _ => by simp only [List.findIdx?_cons]; simp at hit; simp [hit]
  | a :: F, k + 1, hk, hit, prev => by
    have a0 : f a = false := prev 0 (by omega)
    have ih := findIdx_some f F k (by simp at hk; omega) (by simpa using hit)
      (fun i h => by simpa using prev (i + 1) (by omega))
    simp only [List.findIdx?_cons, a0, Bool.false_eq_true, if_false, ih, Option.map_some]

theorem findIdx_none {α : Type} (f : α → Bool) :
    ∀ (F : List α), (∀ i (h : i < F.length), f F[i] = false) → F.findIdx? f = none
  | [], _ => rfl
  | a :: F, h => by
    have a0 : f a = false := h 0 (by simp)
    have ih := findIdx_none f F (fun i hi => h (i + 1) (by simp; omega))
    simp only [List.findIdx?_cons, a0, Bool.false_eq_true, if_false, ih, Option.map_none]

variable {F es : List Ent} {out : List Nat} {ps : List (Nat × Nat)} {p : Nat × Nat}

theorem useB_reuse {x : Nat} (h : F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) = some x) :
    useB j le re F (p :: ps) es out = useB j le re F ps es (out ++ [x]) := by
  simp only [useB, h]

theorem useB_new (h : F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) = none) :
    useB j le re F (p :: ps) es out =
      (askB j le re p >>= fun e => useB j le re F ps (es ++ [e]) (out ++ [es.length])) := by
  simp only [useB, h]

theorem useB_nil : useB j le re F [] es out = pure (es, out) := rfl

#print axioms pairs_start
#print axioms pairs_hit
#print axioms pairs_miss
#print axioms pairs_row
#print axioms pairs_last
#print axioms findIdx_some
#print axioms findIdx_none
#print axioms useB_reuse
#print axioms useB_new

end Alias29.U2752.Top.Mem
