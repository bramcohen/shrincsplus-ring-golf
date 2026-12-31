# Direct member payment over the initial positions

Keep the OrderedBill fields, including signed Y, unchanged from
[OrderedTickets](InteriorOrderedTickets2752.md). In its variable context
the required theorem is still

```lean
theorem OrderedBill.paid {s : Finset Case} {n : ℕ} (p : OrderedBill S s n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q)
```

For each c rewrite the inner member sum backwards by average and use
the ExactSource witness supplied at c. Unfold exactValue, rewrite the
zip as rat_sum and replace the initial list by p.init. The resulting
sum ranges over the same initial positions for every c. For position i
the second component is at most Y c 0 (p.read i). Multiply by the
nonnegative natural weight p.init.getD i 0. The positive denominator
and handoff preserve this comparison.

Pull handoff and the common denominator outside the sum over c, then
commute the two finite sums. At each i pull out its weight, use
ordered_pool at p.read i, and multiply back. The resulting rational
sum is exactly the cast of the left of p.cap. This works with repeated
indices and the empty list, and has no sign premise on Y. There is no
need to map the positions to a finite type and back, or to import the
separate unsigned prefix induction. Keep PrefixBill available on its
own for clients needing its independent statements.

The old two linked files total 3437 + 3624 bytes. Count the new
OrderedTickets file against these once, only if PrefixBill is optional.
No μG or time credit.
