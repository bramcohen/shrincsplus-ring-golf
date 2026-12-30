# Reader source payment at 2,752

**Pass at paper level under the stated physical inputs.** I checked [ReaderPreparation §§3–4](ReaderPreparation2752.md#L162) and [ReaderService §5](ReaderService2752.md#L188) against [GridBounds.source](../../src/Uniform2752ReaderGrid.lean) at main `7a725de666`. Use the tag of ReaderPreparation, which omits the actual starts. The construction below makes the source inequality an equality for the actual suffix fees and marks. It does not supply the physical gate, release, target or installed-win proofs.

## The tag and the draw

Let q = Q−2 ≥ 4. At a live leaf z take b = (z,i) with weight w(b) = p(z)s_z(i), grouping equal outcomes of the entire selector SF. Retain its private compiler coins. Given b, the observation y is the triple of starts r, options H and the **original full** service tape d. In [atomLaw](../../src/Uniform2752ReaderAtoms.lean#L51) the factors are the start tabulation at gameAt b, ST at the same decoder used for the selector, and the uniform tape. The start distribution is uniform Salt, as used in [StatusKeyed](../../src/Uniform2754StatusKeyed.lean#L197). [ST and SF](../../src/Alias29ColumnDraws.lean) are separate draws given the decoder. Conditioning on the selected function does not restrict H. This remains true when several draws encode that function. Merging tags only by their combined physical answers would require a new argument.

There is one important indexing detail when applying [ReaderMeasureProof §§3–4](ReaderMeasureProof2752.md#L139). Line 144 draws the low 92 bits r together with the high 164 bits. The prefix described at line 206, read literally as removing just H, d and the selector, would remember r. **Project away r as well** to obtain z, as specified in [ReaderTagLaw §1](ReaderTagLaw2752.md#L62). Keep the independent source placeholders, the high parts and all coordinates needed for K. This projection only changes the tag index. Keep r on the physical copy.

Indeed r is an independent uniform array. The normalized key uses y_nonW on the salt coordinates. The W blocks, usage test, decoder, selector law and completion sizes do not depend on r. The service uses the opening as an input and has no access to r through the panel. Sum the projected leaf weights over r to get p(z), then draw r in y. This leaves the joint measure unchanged. The same operation cannot be made after conditioning on the installed table. In a two-start example, putting the actual start into b would make its conditional probability one where atomLaw gives one half.

## Pointwise replay

For the service s at b let c be the first projection of erun at lifetime 2⁴⁰ and let z′ clear only otherBad. [ServiceTag.replay](../../src/Uniform2752ReaderReplay.lean#L33) identifies the full observations at z′, and [PhysicalTag.at_suffix](../../src/Uniform2752ReaderClock.lean#L55) identifies observation 4+j with the packed session observation at j. When applying this to a separately specified grid, the tree, labels and specialized service must agree, exactly the ht, hx and same premises of [replay_grid](../../src/Uniform2752ReaderGateReplay.lean). This is where the physical service identification enters.

[act](../../src/Uniform2752ReaderService.lean#L152) takes unframed padding before the cache test. Each of the first four positions therefore uses [row 6](../../src/Uniform2752FinalPExtMeterRates.lean#L71), cost f = 2⁻¹²⁸, one use and no mark. [Calm.reset and tick_suffix](../../src/Uniform2752ReaderCalm.lean#L37) restart the suffix at zero balance and initial memory. They also preserve the tape index on repeats and signs. Missing observations take row 11 with zero uses and fee, so their increasing balance adds no charge. Use the actual guarded choices, including the fallback on insufficient balance. Replacing them by unguarded proposals would require separate proofs of the guards.

Set T to the sum of the q−4 suffix fees and η to signal at c **or** some suffix mark at z′. Fees are nonnegative by validity. [terminalPay](../../src/Uniform2752ReaderSuffix.lean#L122) and [bill](../../src/Uniform2752ReaderAtoms.lean#L68) give

    castQ (T + ind η) = s.bill (gameAt b) y.

There is a single indicator even for several hits together with a signal. The fee is added on that event as well. [readout_split](../../src/Uniform2752ReaderReplay.lean) adds exactly 4f to this suffix bill, with no further launch payment in source. The original signal is never evaluated on z′.

## Direct application to the grid

Give an unusable copy tag none, arbitrary observation, T = 0 and false η. For the other copies use b and y above. Apply [ReaderGridTransfer §4](ReaderGridTransfer2752.md) to the indicator of each pair (b,y), before exchange. With C = card Ω and B = 2²⁵⁶, the number of copies with this pair divided by CB is

    w(b) · Pr[y | atomLaw q (gameAt b) (optionsAt b)].

This follows by summing over the exterior multiplicities and reindexing each column's completion multiplicities separately. The column test sees the original tape. It needs neither independence between columns nor conditioning on a win. Thus count in [source_counts](../../src/Uniform2752ReaderSource.lean) holds with equality. Its idle premise holds by definition, and active follows from the pointwise identity and PhysicalTag.calm. Equivalently, sum over observations using [bill_mean](../../src/Uniform2752ReaderAtoms.lean#L71). The mean equals Σ_b w(b) restAt b. No idle representative appears in a live slot. The same argument works for every choice of that representative.

## Cross-check by the amount

[Slot.chargeAt](../../src/Uniform2752ReaderCharge.lean) agrees with the tables expectation in §3. Slot.bound uses the actual strong or wide decoder, and tables_permitted covers exactly the two lifetimes. The quote is nonnegative, so zero-mass usable keys with no matching tag satisfy the comparison. The correction at exponent zero vanishes. For the expectation use [Tags.rect and Tags.expect](../../src/Uniform2752ReaderPreparation.lean) and [source_average](../../src/Uniform2752ReaderTags.lean#L142). With unusable mass ε, the result is

    ε + 4f(1−ε) + Σ_b w(b) restAt b.

This agrees with equation (3). The direct proof above also avoids subtracting any potentially infinite expected value.

[Exact finite check](scripts/ReaderSourceReview2752.py) uses six tags and 864 copies with repeated selectors, coincident keys, zero mass, an unusable leaf, unequal option probabilities and overlapping signals and hits. It checks both identities and the effect of retaining the start in the tag. Run `python3 -I -B docs/reduction/scripts/ReaderSourceReview2752.py`. No Lean build was used for this review.
