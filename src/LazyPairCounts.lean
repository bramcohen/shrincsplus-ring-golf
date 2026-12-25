import Alias29PortShape
import Alias29PortPairStop

/-! The chronological list and the prefix count at a lazy join. Each position
counts, even when several payloads or labels are equal. The last read can
belong to the left child without a corresponding read on the right. -/

open Finset ShrincsGolfCandidate.Match

namespace Uniform2752.LazyPair

variable {V R : Type} {N : ℕ}

/-- The children in their own output orders, starting with the left child. -/
abbrev Tape (N : ℕ) (V : Type) := (Fin ((N+1)/2) → V) × (Fin (N/2) → V)

def labels (f : V → R) (p : Tape N V) : Tape N R := (f ∘ p.1, f ∘ p.2)

lemma take_shorter {xs ys : List V} {s t : ℕ}
    (h : xs.take t = ys.take t) (le : s ≤ t) : xs.take s = ys.take s := by
  simpa only [List.take_take, min_eq_left le] using congrArg (List.take s) h

private lemma entry {xs ys : List V} {s t : ℕ}
    (h : xs.take t = ys.take t) (lt : s < t) : xs[s]? = ys[s]? := by
  simpa only [List.getElem?_take, if_pos lt] using congrArg (fun zs => zs[s]?) h

/-- The two child prefixes determine the entire ordered discovery list. -/
theorem disc_local (r : V → V → Bool) {xs ys xs' ys' : List V} {s : ℕ}
    (l : xs.take ((s+1)/2) = xs'.take ((s+1)/2))
    (h : ys.take (s/2) = ys'.take (s/2)) :
    disc r xs ys s = disc r xs' ys' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [disc, disc, ih (take_shorter l (by omega)) (take_shorter h (by omega))]
    unfold newp
    split
    · rw [entry l (show s/2 < _ by omega), take_shorter h (show s/2 ≤ _ by omega)]
    · rw [entry h (show s/2 < _ by omega), take_shorter l (show s/2+1 ≤ _ by omega)]

variable [DecidableEq R]

def agrees (f : V → R) (x y : V) : Bool := decide (f x = f y)

def found (f : V → R) (p : Tape N V) :=
  disc (agrees f) (List.ofFn p.1) (List.ofFn p.2)

/-- Convert `disc_length` to the finite position count used in the cost law.
Pad only the proof's lists to equal lengths. Neither the pad nor any position
after the current half-step can affect the list. -/
theorem found_length (f : V → R) (p : Tape N V) {s : ℕ} (hs : s ≤ N) :
    (found f p s).length = Pair.cntP s (labels f p).1 (labels f p).2 := by
  by_cases zero : s = 0
  · simp [zero, found, disc, Pair.cntP]
  let extend {n : ℕ} (a : Fin n → V) (i : ℕ) :=
    if h : i < n then a ⟨i, h⟩ else p.1 ⟨0, by omega⟩
  have pad {n k : ℕ} (a : Fin n → V) (hn : k ≤ n) (hk : k ≤ N) :
      (List.ofFn a).take k = ((List.range N).map (extend a)).take k := by
    apply List.ext_getElem (by simp [min_eq_left hn, min_eq_left hk])
    intro i hi _
    simp only [List.length_take, List.length_ofFn] at hi
    have h : i < n := by omega
    simp [extend, h]
  unfold found
  rw [disc_local _ (pad p.1 (show (s+1)/2 ≤ _ by omega) (by omega))
    (pad p.2 (show s/2 ≤ _ by omega) (by omega)), disc_length _ _ _ _ _ (by omega),
    ← sum_product', sum_boole, Nat.cast_id]
  symm
  unfold Pair.cntP
  refine card_bij (fun q _ => (q.1.val, q.2.val)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    simpa [mem_product, agrees, extend, labels] using hq
  · intro q _ u _ hu
    simpa only [Prod.ext_iff, Fin.ext_iff] using hu
  · intro q hq
    simp only [mem_filter, mem_product, mem_range, agrees, decide_eq_true_eq] at hq
    have l : q.1 < (N+1)/2 := by omega
    have r : q.2 < N/2 := by omega
    refine ⟨(⟨q.1, l⟩, ⟨q.2, r⟩), ?_, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, hq.1, ?_⟩
    simpa [extend, l, r, labels] using hq.2

/-- The stopping rule used by `Match.lzy` and the cost law count exactly
the same reads, including when there are too few pairs. -/
theorem tau_eq_used (f : V → R) (p : Tape N V) (t : ℕ) :
    tauH (agrees f) (List.ofFn p.1) (List.ofFn p.2) t = Pair.used N t (labels f p) := by
  unfold tauH Pair.used
  rw [List.length_ofFn, List.length_ofFn, show (N+1)/2 + N/2 = N by omega]
  congr 1
  refine filter_congr fun s hs => ?_
  rw [← found_length f p (mem_range.mp hs).le]
  rfl

#print axioms disc_local
#print axioms found_length
#print axioms tau_eq_used

end Uniform2752.LazyPair
