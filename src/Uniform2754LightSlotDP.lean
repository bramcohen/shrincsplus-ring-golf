/-!
UNTESTED (not built by the author).

Slot recurrences.  The ratio of a product-form step is multiplied slot by slot (free, y and z slots enter
`incomingWord` independently), so a bound of its maximum over the slot counts comes from a recurrence in each
count instead of a cover of boxes.  Generic statements, in naturals with a monotone one-step transfer `T a`:

* `dp_bound`: if `g (a+1) ≤ T a (g a)`, `g 0 ≤ m 0` and the table `m` satisfies `T a (m a) ≤ m (a+1)` (checked for
  the finitely many `a` below the cutoff, a few thousand numbers per load) then `g a ≤ m a` for every `a`;
* `dp_tail`: past a cutoff `a0` a non-increasing step keeps the bound of the cutoff table: if `g a ≤ B` for `a ≤ a0` and
  `g (a+1) ≤ g a` for `a ≥ a0` then `g a ≤ B` for every `a`;
* `dp_bound2`, `dp_tail2`: the same in a second count, the first one fixed in the hypothesis of each row.

No `sorry`.
-/
namespace Uniform2754.LightSlot

theorem dp_bound (g m : Nat → Nat) (T : Nat → Nat → Nat) (hT : ∀ a x y, x ≤ y → T a x ≤ T a y)
    (h0 : g 0 ≤ m 0) (hs : ∀ a, g (a + 1) ≤ T a (g a)) (hm : ∀ a, T a (m a) ≤ m (a + 1)) :
    ∀ a, g a ≤ m a := by
  intro a
  induction a with
  | zero => exact h0
  | succ a ih => exact Nat.le_trans (hs a) (Nat.le_trans (hT a _ _ ih) (hm a))

theorem dp_tail (g : Nat → Nat) (a0 B : Nat) (hB : ∀ a, a ≤ a0 → g a ≤ B)
    (hstep : ∀ a, a0 ≤ a → g (a + 1) ≤ g a) : ∀ a, g a ≤ B := by
  intro a
  by_cases ha : a ≤ a0
  · exact hB a ha
  · have key : ∀ d, g (a0 + d) ≤ B := by
      intro d
      induction d with
      | zero => exact hB a0 (Nat.le_refl _)
      | succ d ih => exact Nat.le_trans (hstep (a0 + d) (Nat.le_add_right _ _)) ih
    have h := key (a - a0)
    rwa [Nat.add_sub_of_le (by omega)] at h

theorem dp_bound2 (g m : Nat → Nat → Nat) (T : Nat → Nat → Nat → Nat) (hT : ∀ b a x y, x ≤ y → T b a x ≤ T b a y)
    (h0 : ∀ b, g b 0 ≤ m b 0) (hs : ∀ b a, g b (a + 1) ≤ T b a (g b a))
    (hm : ∀ b a, T b a (m b a) ≤ m b (a + 1)) : ∀ b a, g b a ≤ m b a :=
  fun b => dp_bound (g b) (m b) (T b) (hT b) (h0 b) (hs b) (hm b)

theorem dp_tail2 (g : Nat → Nat → Nat) (a0 : Nat) (B : Nat → Nat) (hB : ∀ b a, a ≤ a0 → g b a ≤ B b)
    (hstep : ∀ b a, a0 ≤ a → g b (a + 1) ≤ g b a) : ∀ b a, g b a ≤ B b :=
  fun b => dp_tail (g b) a0 (B b) (hB b) (hstep b)

#print axioms dp_bound
#print axioms dp_tail
#print axioms dp_bound2
#print axioms dp_tail2
end Uniform2754.LightSlot
