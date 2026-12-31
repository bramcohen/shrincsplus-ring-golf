# Using the difference test at the Product check boundary

Open ChainCompact and Product.CellCommon. Use ProductBorrow.borrow
for positive lanes, keeping the existing terms, lane zero and guard.

```lean
def decreasing (x : Nat × Nat) : Bool :=
  decide (fieldAt 144 x.2 3 = x.1) &&
  borrow 48 (x.2 >>> 576) (x.2 >>> 432)

def enough (A : Nat) (x : Nat × Nat) : Bool :=
  decreasing x && decide (x.1 < 2^76) &&
  borrow 48 A (2^68 * (x.2 >>> 576))

theorem anti_ok (x : Nat × Nat) (ok : decreasing x = true)
    (i : Nat) (hi : i < 48) :
    pairLane x (i+1) ≤ pairLane x i

theorem enough_ok (A : Nat) (x : Nat × Nat) (ok : enough A x = true)
    (i : Nat) (hi : i < 48) :
    fieldAt 144 A i ≤ 2^68 * pairLane x (i+1)
```

The ith digit after shifting by 144k bits is digit k+i of the
original word by shift composition. For decreasing the two digits
are number 4+i and 3+i. The latter is lane zero when i = 0 by the
first test. Otherwise these are the two adjacent positive lanes.

Induction now bounds every lane up to and including 48 by lane
zero. To multiply a word by 2^68, suppose the first i+1 digits are
below 2^76. Induct on i. At zero use the remainder law and the
strict bound. At the successor digit write X = R q + r. Since
2^68 r < R we have (2^68 X)/R = 2^68 q, reducing the claim to
the induction hypothesis. Apply this to X shifted by 576 bits.
Thus the second borrow test gives exactly the required comparison
on each accumulator digit.

For checkWellFormedAt replace the 48-lane comparison by decreasing
or the old comparison. Keep the other 72 equalities. For checkStepAt
replace the final 48-lane comparison by enough or the old comparison.
One implication uses the two lemmas above and List.all_eq_true. For
the reverse implication choose the original disjunct. In particular
both Boolean answers are unchanged even for malformed banks. There
is no new unverified bit bound.
