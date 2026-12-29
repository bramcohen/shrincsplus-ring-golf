import RetainCommon2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false

def band (u b q lo hi : Nat) (xs : Bundles Row) :=
  radix stateIndex 27 (render (cachedVec u b q)
    (xs.filter fun x => decide (lo ≤ x.1.k+x.1.n ∧ x.1.k+x.1.n ≤ hi)))

theorem filtered (F : Output → Nat) (u b q : Nat) (p : Row → Bool) (xs : Bundles Row) :
    value F (render (cachedVec u b q) (xs.filter fun x => p x.1)) =
      (xs.map fun x => if p x.1 then value F (cachedVec u b q x.1 x.2) else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x.1 <;> simp [h, render, append_eq] at ih ⊢ <;> exact ih

theorem join_band (F : Output → Nat) (u b q lo mid hi : Nat) (hl : lo ≤ mid)
    (hh : mid ≤ hi) (xs : Bundles Row) :
    value F (band u b q lo hi xs) =
      value F (band u b q lo mid xs ++ band u b q (mid+1) hi xs) := by
  simp only [band, append_eq, radix_eq]
  rw [filtered F u b q (fun a => decide (lo ≤ a.k+a.n ∧ a.k+a.n ≤ hi)),
    filtered F u b q (fun a => decide (lo ≤ a.k+a.n ∧ a.k+a.n ≤ mid)),
    filtered F u b q (fun a => decide (mid+1 ≤ a.k+a.n ∧ a.k+a.n ≤ hi))]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> omega

theorem whole_band (F : Output → Nat) (u b q : Nat) (xs : Bundles Row) :
    value F (render (cachedVec u b q) xs) = value F (band u b q 0 q xs) := by
  rw [band, radix_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1.k+x.1.n ≤ q
    · simp [render, h, append_eq] at ih ⊢
      exact ih
    · have hz : cachedVec u b q x.1 x.2 = [] := by rw [cachedVec, if_neg (by omega)]
      simp [render, h, hz] at ih ⊢
      exact ih

def firstRows (s : Config) :=
  (radix (fun x => rowIndex x.1) 26
    (expand (freshColumns s.q) (youngList s.u 1 s.q (mass s 0)))).foldr attach []

theorem first_eq (s : Config) (F : Output → Nat) :
    value F (common s 2) = value F (band s.u 1 s.q 0 s.q (firstRows s)) := by
  have scaleOne {α : Type} (xs : Batch α) : RetainBatch2752.scale 1 xs = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [RetainBatch2752.scale] at ih ⊢
  rw [common, if_neg (by decide), radix_eq, inject, multiplier, if_pos rfl, scaleOne,
    common, if_pos rfl, cachedMerged, append_eq]
  simp only [expand, List.flatMap_nil, List.nil_append, value, Nat.add_zero]
  exact whole_band F s.u 1 s.q (firstRows s)

end RetainPacked2752.Products
