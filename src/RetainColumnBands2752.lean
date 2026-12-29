import RetainCached2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false

def slice (u b q : Nat) (p : Column → Bool) (xs : Batch Column) :=
  radix stateIndex 27 (cachedRows u b q (xs.filter fun x => p x.1))

def interval (lo hi : Nat) (x : Column) :=
  decide (lo ≤ x.1.k+x.1.n ∧ x.1.k+x.1.n ≤ hi)

theorem value_interval (F : Column → Nat) (lo mid hi : Nat) (hl : lo ≤ mid)
    (hh : mid ≤ hi) (xs : Batch Column) :
    value F (xs.filter fun x => interval lo hi x.1) =
      value F (xs.filter fun x => interval lo mid x.1) +
      value F (xs.filter fun x => interval (mid+1) hi x.1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, interval, decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> (try simp only [value]) <;> omega

end RetainPacked2752.Products
