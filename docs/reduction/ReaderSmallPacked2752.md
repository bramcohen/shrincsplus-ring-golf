# Two packed sweeps for the selection diagonal

W19.27 is an alternative to W19.26. Use its cell_next and
cell_limb proofs with a different evaluation schedule. In
particular this cost includes the underlying scalar identities.

## Adjacent pairs in one operation

For L+1 digits in decreasing significance let

    P(L,f) = ∑ i ≤ L, f(i) B^(L−i).

Use B = 2^600. A transcription target after defining revPack
by the sum above, with base as its first argument, is

```lean
theorem pair_pack (B L c d : ℕ) (f : ℕ → ℕ) (hb : 1 < B)
    (h : ∀ i ≤ L+1, f i < B)
    (hs : ∀ i ≤ L, c*f i + d*f (i+1) < B) :
    (c * (revPack B (L+1) f / B) + d * revPack B (L+1) f) %
      B^(L+1) = revPack B L (fun i => c*f i + d*f (i+1))
```

Write z = P(L+1,f). The last digit is below B so z/B=P(L,f).
Splitting off the first digit gives z=f(0)B^(L+1)+P(L,f shifted).
Expand the weighted sum of these equations. Removing the high
multiple of B^(L+1) leaves the claimed sum, which is strictly
below B^(L+1) by hs. The latter bound follows by induction,
splitting off the final digit at each step.

## Sweeps

Take the checked reversed row word of W19.26 with digits
bounded by M=2^256. Check N ≤ 28, q positive, p ≤ 4q and
4 M max(5,p+q)^N < B. The input word may be reduced modulo
B^(N+1) before the first step. For the original word this
already follows from the field bounds in rowCheck.

* Start with the row. At length i+1 emit the top digit by
  shifting right 600i. If i is positive use pair_pack with
  L=i−1 and (c,d)=(1,4). Concatenate the emissions in order
  by multiplying the accumulator by B and adding each digit.
  By the pure sweep invariant in W19.26 this leaves the word
  whose digits in decreasing significance are cell 0 w.
* Now at length i+1 emit the low digit. If i is positive apply
  pair_pack with (c,d)=(4q−p,p) and divide the resulting
  **whole word** by four. The scalar cell_next identity makes
  every numerator exactly four times the new cell. Factor
  four outside the finite sum and cancel, giving the next
  packed row exactly. Merely testing divisibility of the low
  digit would be insufficient to justify this operation.
  The emitted sequence is the desired diagonal in reverse.

Pure step r has digits bounded by M 5^r. For cell j w the
bound is M (p+q)^j 5^w by the nonnegative scalar operators.
Thus every numerator before the division fits by the stronger
guard above, including the maximum degree j+w=N. No carry
can affect the retained part. Use the original check for
parameters outside the guarded domain. Preserve all growth,
comparison and ceiling tests as in W19.26.

## Cost

The extended scripts/ReaderSmallDiagonal2752.py compares both
schedules against the same 94374 limbs at 315d20a4c. The guard
passed throughout. The packed schedule used 85260 pure and
85260 mixed updates in place of 1321530 scalar updates, all
with shifts, masks and multiplications by small constants.
The digest remains the one in ReaderSmallDiagonal2752.md.

Allow +19000 B total including the common proofs, 0 μG and
zero CPU credit until queue measurements. This replaces the
W19.26 price and is independent of W19.25. Risk is high until
measurement confirms that the two sweeps reduce as single
passes under the kernel and that intermediate words fit the
memory budget.
