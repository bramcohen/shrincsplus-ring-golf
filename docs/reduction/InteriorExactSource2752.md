# Stop the physical Interior proof before prefix rounding

Work in History at 9c25b7459. Use the variables and opens of the
original theorems. The necessary comparison is already available
as Program.Checked.exact_bound. Using value_bound here would require
the full per-case rounded evaluation, defeating prefix pooling.

```lean
theorem scaled_exact (a : Program State) (hr : 0 < r)
    (hm : a.mark = mark) (full : FullPayment F c a)
    (len : p.blocks.length = 11)
    (checked : (scaled a i r).Checked p State v e) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤
      r * (p.exactValue / ((16 * 2^k.val : ℚ)^q * 2^200))
```

Use the proof of scaled_bound verbatim with checked.exact_bound
instead of checked.value_bound recur ev. Omit kernelCost from the
last rewrite list since the quotient is explicit. Keep scaled_bound
as a corollary by monotonicity under division by the positive
denominator and multiplication by positive r, using p.rounded
recur ev. The mark and the factor at the one first date are unchanged.

```lean
theorem schedule_exact {p : Inputs} {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ}
    (i : Fin 11) (n : ℕ) (h : Ends n q p G) (hq : q ≤ 28) (pos : ∀ a b, 0 ≤ G a b)
    (fit : EntryFit p.den p.blocks phys) (mix : MixFit p.front p.blocks H)
    (w0 : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (full : FullPayment F c (program n q G w))
    (first : ∀ s, PhysicalDate phys H p (scaled (program n q G w) i handoff) addr i.val s)
    (other : ∀ b, b < 11 → b ≠ i.val → ∀ s, PhysicalDate phys H p (program n q G w) addr b s) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤
      handoff * (p.exactValue / ((16 * 2^k.val : ℚ)^q * 2^200))
```

Use schedule_bound through program_checked and scaled_other, with
scaled_exact in place of scaled_bound and no recur or ev. Recover
schedule_bound by the same monotonicity as above.

In InteriorParamCheck rename the structure SourceCheck through
the field other to ExactSource, with just the parameters S and c.
Move recur and eval into the extending structure below.

```lean
structure SourceCheck (S : Source k q) (c : Case) (f : Kernel)
    extends ExactSource S c where
  recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial
  eval : p.roundedValue = some (f k q c (previous k q c))

theorem ExactSource.bound {S : Source k q} (d : ExactSource S c) :
    avg (fun b => avg (S.family.toPaths.sched selected c b)) ≤
      handoff * (d.p.exactValue / ((16 * 2^k.val : ℚ)^q * 2^200))
```

Apply schedule_exact to d.firstDate, d.ends, S.size,
guardRate_nonneg d.pos, d.fit, d.mix, d.nn, the full payment,
d.first and d.other. Use full_of_slices and split on supported.
For the live branch obtain B, its Fintype instances and the quote
from d.slices. Supply the slice index Finset (Fin q) × Offsets
and sourceSlices. Use inactive as in Certificate.bound otherwise.
The old SourceCheck.bound statement is unchanged. Apply the new
bound to d.toExactSource then use p.rounded and monotonicity.
The constructor for SourceCheck now takes an ExactSource and two
evaluation proofs. There are no direct constructor clients in the
ticket branch at this snapshot.

For prefix_members in InteriorPrefixBill2752 it now suffices at
each c to give a d : ExactSource S c and the unrounded inequality
d.p.exactValue ≤ ∑ i, (init i : ℚ) * X c i. The latter still needs
the suffix and common prefix argument. PhysicalDate, EntryFit,
MixFit and the actual string pricing are retained in full.
