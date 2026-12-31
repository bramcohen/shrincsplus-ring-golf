# Four-date blocks for direct retained checks

Use the section of ofDelta in Retained.Recorded at 5f62127c7.
A block is an interval of dates, including the left endpoint only.

```lean
def DateBlock (e lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∀ b, supported 1 j b → Certified e j b

theorem joinDates {e lo m hi : ℕ}
    (l : DateBlock e lo m) (r : DateBlock e m hi) : DateBlock e lo hi := by
  intro j hj hk
  exact if h : j < m then l j hj h else r j (Nat.le_of_not_gt h) hk

theorem dates1_0 : DateBlock 1 0 4 := by
  intro j hj hk b hb
  interval_cases j <;> cases b
  all_goals try (exfalso; revert hb; unfold supported; decide)
  all_goals apply ofDelta
  all_goals unfold Delta Raw.Valid
  all_goals decide +kernel

theorem bucket1 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 1 j b
```

At k one, support is the implication from the true flag to
6 ≤ j+2. Thus the first block has exactly four supported cases,
the false flags, and each subsequent block has eight. In the first
block the failed support test discharges the other four goals by
contradiction. It is redundant elsewhere. Every supported case
still invokes ofDelta on its original inputs and keeps a separate
kernel test. No endpoint data are shared across two tests.

For each endpoint e use lo = 0,4,…,32 and hi = lo+4. For bucket1
and the other eight buckets compose the corresponding nine proofs
by joinDates, then specialize at j using Nat.zero_le and hj, b and
hb. Splitting at the intermediate endpoint routes equality to the
right, hence there is no missed boundary. The nine blocks per
endpoint cover 9 times (4+8 times 8) = 612 supported checks overall.
Replace the individual certificate names used only by the old buckets.
Keep the public buckets and all. The intended resource bound is
at most eight price checks per declaration. Peak memory still needs
measurement on the queue.
