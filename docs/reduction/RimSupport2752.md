# Exact support of the 78 ledger on the completed-34 route

For G9.3 at c62a59a2c601966b1edf6add5b43aab7539e0e99 replace
whole entries of Uniform2754RimArithmeticEndExact78Closed2752
by zero. Preserve the outer list, all row lengths, exports and
all entries on the following support.

    keep c h := h ≤ 2 ∨ (c < 6 ∧ c+h ≤ 34)

The target is the existing completed-34 proof with the same
transfer bounds and prescribed fees. It does not require the
stronger MixedReplay proposition on all cells.

## Checks

Write z' for the new ledger and z for the old one. The new entry
is between zero and the old one everywhere. In EndCross.crossRow
the only use of the entry is z·b ≤ a·d. In Margin.marginRow it
is (z·2^58+d)·b ≤ a·d·2^58. All quantities are naturals.
Both tests are downward closed on the entry, with all indices,
exponents and denominators unchanged. By induction on the row
length, followed by the list of rows, both Boolean successes
are preserved. The margin test drops three leading cells, which
commutes with pointwise comparison of same-length lists.
Keep both kernel tests with z' as input. This argument justifies
their expected result and requires no old table in the submission.

For exact consumers the restriction matters.

* The center, one and double checks have h≤2 throughout the
  triangle. For numerator_checked and numerator_four the
  additional cases have c+h≤4. The h=3 stripe of ReducedD2
  has c<6. All these entries remain exact.
* In EndIntervalFill and EndIntervalRadius the concrete checks
  are agrees on leftToCheck 28 or 34. Membership includes c<6
  by the product in remaining and c+h≤n by its filter. Thus
  even the larger 170-entry agreement uses only retained cells.
  The deployment supplies MixedUpper on openCells and exact
  agreement for c<6 and c+h≤28. The same restriction holds for
  the completed ShrinkTrim proof. A lemma conditional on full
  MixedReplay or MixedAccuracy remains an implication about
  the new ledger. Do not instantiate it with a proof about
  the old ledger. The route here uses completed34 instead.
* In ChainRimBridge the c≥6 branch reads pulse0. Otherwise at
  c+i≤28 the signed difference of order i at offset zero reads
  only positions 0 through i. Inductively the value at offset
  a reads positions a through a+i, since the next difference
  uses adjacent positions. Thus every required nums value,
  including its positive part, is unchanged. The same reasoning
  applies to the truncated LightBareStrip calculation. No
  numerical extrapolation to larger orders is warranted.

The zeroing is a new data choice for these proofs. It would be
incorrect to claim that it preserves equality to the old producer
on the entire triangle. Recheck the data consumers on any changed
manifest and retain the axiom probes and verifier replay.

## Price

Run `python3 -I -B docs/reduction/scripts/RimSupport2752.py`.
The [script](scripts/RimSupport2752.py) verifies the row breaks,
counts 411 retained cells and sizes the source with each of the
2749 other expressions replaced by a single ASCII zero. SHA256
of the new triangle substring as delimited there is
`c7fcc71c9080ac24aa5ca99b44ea79ad2f4c59cb35dadb75f57e02785ad8e7a5`.

| Direction | Δ μG | Δ s | Δ B | Risk |
|---|---:|---:|---:|---|
| neutral | 0 | 0 | −1751959 | medium |

Use 1917126 B before and 165167 B after. Time credit is zero
until measured. Compared with the 640097 B saving in SizeTrades
the incremental saving is **1111862 B**. This replaces the
overlapping piece of SourceStructure row 4 at f5ee41038. If
75% of its 1276843 B residual was already removed for this file,
only about **154230 B** is additional. This route uses no new
generator at proof time.
