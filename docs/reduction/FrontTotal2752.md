# One checked total per ordinary Front rate

Replace 30 post-rounding literal lists and mainTab by one equality
per rate, splitting the computation only if required for memory.
The [existing termP](../../src/Uniform2752RetainedFrontMain.lean)
already rounds each term separately. Its denominator buys enough
space that even the **sum** can use the original width, without
the 325-bit extension of ReaderFrontBlocks2752 at 0612043c3.

Use Uniform2752RetainedFrontMain and its opens.

```lean
noncomputable def roundedAt (r i t : Nat) :=
  termP i (partialW 320 29 r caps29 i) (t / 21) (t % 21)
noncomputable def finalWord (r : Nat) :=
  ((List.range 30).map fun i => packR 320 (roundedAt r i) 168).sum

theorem term_room (i P h col : Nat) : termP i P h col < 2^314
theorem total_room (r t : Nat) :
    ((List.range 30).map fun i => roundedAt r i t).sum < 2^320
theorem main_total (r : Nat)
    (safe : ∀ i < 30, partialW 0 29 r caps29 i < 2^320)
    (h c : Nat) (hh : h < 8) (hc : c < 21) :
    mainH 29 r caps29 h c = fieldAt 320 (finalWord r) (21*h+c)
```

For term_room the inactive case is immediate. In the active branch
put x = fieldAt 320 P t and d = 91·26^i. Nat.mod_lt gives x < 2^320
even for an arbitrary P. Since d ≥ 91, we have x+d−1 < 2^314·d
by (2^314−1)·91 ≥ 2^320. Apply Nat.div_lt_iff_lt_mul. The
arithmetic uses linear inequalities after normalizing powers of two.
By induction the sum over any list is at most its length times
2^314. At 30 this is below 2^320.

Use packR_sum from RetainedFrontWalk, then field with total_room.
Expand mainH and reduce 1+min 29 33 to 30. Apply List.map_congr_left
and simplify the index division and remainder by hc. Expand termP,
split on min i CUT ≤ h, and in the active case use partial_field
with safe i, at 21*(h−min i CUT)+c < 168. This last safety input
cannot be replaced by term_room, since it protects the unrounded
field before extraction.

With main_total, check only the zero-width bounds and the equality
of the total word to the supplied witness. Decode its 168 coordinates
directly in HBr. The previously checked extra coordinates are still
added separately. No change in the rate menu, per-term divisions
or μG. The comparison can use sums over chunks of i followed by
addition, because the final packing is linear after rounding.
Neither the equality nor the guards have been timed in Lean here.

## Payload check

Run [FrontTotal2752.py](scripts/FrontTotal2752.py) on the src directory
of 3ebc9588313a461fe839d02c28a575bafeb3e74a. All 600 original
sparse arms fit the bound and all 3,360 extracted coordinates match
the original mainTab values. The largest sum uses 211 bits. The
20 hexadecimal words occupy 268,239 characters including prefixes,
before any declarations and proofs. The original 20 full sources
occupy 1,447,357 raw bytes. The two summary lines have SHA-256
`5edd2f915c4623f9070001d782c6dc44d323ee72bfa6cbbc4e538e7d1dfa1a08`.
This checks the packaging of the existing data. It does not validate
the source walks or demonstrate that one kernel invocation fits.
