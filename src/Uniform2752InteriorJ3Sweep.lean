import Uniform2752InteriorJ3Vec
import Uniform2752InteriorBandSievePacked

/-! The descending sweep of InteriorLoadBound2752 section 5.1. Over a gap list in
decreasing order, the entries with gap at least `low` are a prefix, and lowering
`low` extends it (`filter_eq_takeWhile`, `takeWhile_step`). `absorb_spec`: the
packed running maximum over a block of entries is, lane by lane, the reference
`vmax` fold. `sum_look`: a sum over all lows against a sparse descending row
is the sum over its entries. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSievePacked Finset

section Lists
variable {α : Type} (key : α → Nat)

theorem filter_eq_takeWhile (low : Nat) : ∀ (l : List α), l.Pairwise (fun a b => key b < key a) →
    l.filter (fun e => decide (low ≤ key e)) = l.takeWhile (fun e => decide (low ≤ key e)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    by_cases hk : low ≤ key a
    · simp [List.filter_cons, List.takeWhile_cons, hk, ih hl]
    · have : l.filter (fun e => decide (low ≤ key e)) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; have := ha b hb; simp; omega
      simp [List.filter_cons, List.takeWhile_cons, hk, this]

theorem takeWhile_step (low low' : Nat) (hl : low' ≤ low) : ∀ (l : List α),
    l.Pairwise (fun a b => key b < key a) →
    l.takeWhile (fun e => decide (low' ≤ key e)) =
      l.takeWhile (fun e => decide (low ≤ key e)) ++
        (l.dropWhile (fun e => decide (low ≤ key e))).takeWhile (fun e => decide (low' ≤ key e)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    obtain ⟨_, hl'⟩ := List.pairwise_cons.mp h
    by_cases hk : low ≤ key a
    · have hk' : low' ≤ key a := le_trans hl hk
      simp [List.takeWhile_cons, List.dropWhile_cons, hk, hk', ih hl']
    · simp [List.takeWhile_cons, List.dropWhile_cons, hk]

theorem pairwise_dropWhile (p : α → Bool) (l : List α) (h : l.Pairwise (fun a b => key b < key a)) :
    (l.dropWhile p).Pairwise (fun a b => key b < key a) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨_, hl⟩ := List.pairwise_cons.mp h
    rw [List.dropWhile_cons]
    split
    · exact ih hl
    · exact h

theorem dropWhile_takeWhile_ge (low : Nat) : ∀ (l : List α),
    l.takeWhile (fun e => decide (low ≤ key e)) ++ l.dropWhile (fun e => decide (low ≤ key e)) = l :=
  fun l => List.takeWhile_append_dropWhile

end Lists

theorem lsum_range (g : Nat → Nat) : ∀ n, ((List.range n).map g).sum = ∑ k ∈ range n, g k := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sum_look (f : Nat → Nat) : ∀ (B : Nat) (T : List (Nat × Nat)), Desc B T = true →
    ((List.range B).map fun low => f low * look low T).sum = (T.map fun x => f x.1 * x.2).sum := by
  intro B T
  induction T generalizing B with
  | nil => intro _; simp [look]
  | cons x T ih =>
    intro h
    obtain ⟨i, c⟩ := x
    simp only [Desc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hT⟩ := h
    have split : ∀ low, f low * look low ((i, c) :: T) =
        (if low = i then f i * c else 0) + (if low < i then f low * look low T else 0) := by
      intro low
      simp only [look]
      by_cases e : i = low
      · subst e; simp [look_above i i T hT le_rfl]
      · rw [if_neg e]
        by_cases lt : low < i
        · rw [if_neg (Ne.symm e), if_pos lt, Nat.zero_add]
        · rw [if_neg (Ne.symm e), if_neg lt, look_above low i T hT (by omega), Nat.mul_zero]
    simp only [split, List.sum_map_add]
    rw [List.map_cons, List.sum_cons, ← ih i hT]
    rw [lsum_range, lsum_range, lsum_range, sum_ite_eq' (range B) i, if_pos (mem_range.mpr hi)]
    congr 1
    rw [← sum_filter, show (range B).filter (· < i) = range i by
      ext x; simp only [mem_filter, mem_range]; omega]

end Uniform2752InteriorJ3
