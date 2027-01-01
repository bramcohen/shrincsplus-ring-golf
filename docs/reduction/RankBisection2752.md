# Generate the rank check partition by bisection

In Uniform2752RetainedRankPacking at f08f0f77b, in the section of
segment_append in FirstCover.Rank.Packed, use

```lean
theorem splitSegment {F : ℕ → Bool} {a n : ℕ} (_large : 4 < n)
    (left : segment F a (n/2) = true)
    (right : segment F (a+n/2) (n-n/2) = true) :
    segment F a n = true := by
  have h := segment_append left right
  rw [Nat.add_sub_of_le (Nat.div_le_self n 2)] at h
  exact h

theorem checked0 : segment r0 0 34 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel
```

The guard controls the proof search. The split is justified even
without it, since n/2 ≤ n and the adjacent lengths sum to n.
On each successful split solve only the guard by decide. If the
guard fails, the tactic restores the segment goal. For length at
least five both children are positive and strictly shorter, so
induction on length proves termination and exact coverage. The
remaining goals have length at most four and each is checked by
the kernel as in the original. The expression for the start may
contain closed additions and divisions instead of a numeral.

For the fourteen original lengths, in order, the numbers of leaves
are 10, 93, 74, 74, then ten times 64. Comparing the ordered pairs
of starts and lengths with the old declarations gives equality at
all 891 leaves. Only the private use of individual certificates
in the combining proof is removed. Preserve every checked theorem
and the validation of the packed polynomial. Consumer builds must
check the change in resource use from grouping declarations.
