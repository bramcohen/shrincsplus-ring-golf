# One settlement for tagged service at 2752

In Uniform2754.Compiler.Tape.Outer.Joint.Services use the existing
ServiceUnion variables. The two clients need exactly the same comparison
after their pointwise bounds. The extra charge may be signed.

```lean
theorem pay_with (b R : Table) (k : Mask) (side : Table → Tape (Q-2) → ℚ)
    (h : ∀ T ∈ accepted R c ss k, ∀ t, ∀ W ∈ accepted R c ss k,
      Coupled c ss T t W →
      f W ≤ loss c ss t b T + premium c ss Q T t tag + side T t) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - feeMean Q side T)) ≤
      ∑ T ∈ A, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b)
```

Put A equal to the accepted set. Apply averageCompare to A, the assignment
at Q-2 and opened c ss R k (Q-2). The two agreement proofs are exactly
the pair required by h. This bounds the sum of f by the sum of the means
of the three summands. Distribute the expectation and finite sums. Move
the side means to the left by subtraction. The premium sums coincide.
For the remaining term interchange sum and expectation with commuteEv
on both sides. For each tape use charge R c ss t b k and recover to
replace the sum of losses by the sum of prices. The empty case in recover
is essential since one cannot cancel a zero cardinality.

Keep all_paid verbatim through its statement. Take side equal to fee
and apply inclusive at each pair. For trimmed take side equal to
`fun T t => remaining c ss Q T t fee tag b` and apply exact_pay.
Its feeMean reduces to net. No clipping, positivity of remaining,
extra hypothesis or change to the bound occurs. This replaces
signal_bound and signal_trim on this route.

## Optional untagged proof

Make ServiceJoint import ServiceMark directly. Keep commuteEv and recover.
Retain targetRate (MeterBase uses it), intervalAt, Mask, chunk, partition,
total, low_input, averageCompare and feeMean. Make ServiceBudget import
ServiceBill. Place the following declarations there, preserving their
original variable sections and proof order within each group.

* Before paid, move preservedAt, stepDiff and oneOutput from ServiceMark.
* After both, move combined and joint_budget from ServiceJoint.
* Move Covered and global_bound from ServiceCover, low_both and clean
  from ServiceFinish, Events, amount, event_bound and chargedBound from
  ServiceBill.

The moved code has no return edge into the tagged argument. ServiceJoint
was the only direct importer of ServiceBudget. Check both the optional
root and the tagged clients. Keep the optional root outside the linked
calculation. If a delivery includes it, the moved declarations earn no
deletion credit there.

The original byte spans by module are 2875 (Budget), 1726 (Mark),
914 (Joint), 959 (Cover), 921 (Finish) and 2134 (Bill), together 9529
raw bytes or about 5582 at the existing allocation ratio. This is a
gross estimate before print queries, import changes and sharing the two
settlements. Measure the actual linked delta after transcription.
No time credit or additional μG.
