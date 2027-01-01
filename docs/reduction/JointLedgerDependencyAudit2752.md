# Joint ledger and pair audit

Ledger and M13–M16 handoff at f5232030e8, bridge at b85406219b.
Paper review. All figures exact by unfolding or integer arithmetic.
Mass identity and valuations measured by integer multiplication and
counting factors of two in the decimal CoreCheck.K constant.

## Book selection — NOT SOUND

At block 8, Paths.radix 3 = 1445 and lookup 3 = middle, whereas
radix 8 = 2025 and lookup 8 = last. Token 1445 is absent in the former.
Use 8 as representative for blocks 8 through 10. Prove both radix
and lookup agreement by cases on the block. Changing the denominator
alone leaves the wrong tokens.

* buildMaskIn and bookProfiles feed masks and buildMatIn.core, hence
  plain, free and present forced operators in jointLedgers. rankTable
  for book 3 can still hold internally and say nothing about block 8.
* blockAtoms feeds tailMaskCounts. rawTailStep additionally uses
  n * (16*n)^(c_in+m_arr+forced) in its denominator. Both sides of this
  count-to-weight conversion change. Recheck rawStep, jointWeight,
  tailQuiet/Loud, upperPair and the physical row comparison.
* buildTailIn and the coarse Core.tail polynomial do not read bookOf.
  The singleton envelope identity stays true for either book. Its
  coverage needs the actual mode operator, eligible incoming index,
  nonnegative summands and the quiet plus loud bound by tailTotal.
  A missing forced operator cannot be identified with opMatIn by
  unfolding alone (jointLedgers returns none at a zero site).

## M13 divisibility — NOT SOUND as written, actual guard SOUND

The handoff proposes divisibility of mass by
16^43 * 16^28 * (2*2048*32)^14 * 14!.
Its two-adic valuation is 533. Mass equals 2^416 * 14!, valuation 427.
Instead in tailExact take e = c + m + forced + (c - k), with natural
subtraction. The loop gives m + forced ≤ 14 and m ≤ 14.
For (max c,k) = (28,29), (18,7), (12,4), respectively, e ≤ 42,43,34.
Thus 4e + 17m ≤ 410 ≤ 416 and m! divides 14!. This proves the
required divisibility directly. Core packing and successful masks
remain separate obligations before using getD.

## L.3.4.1 — bridge SOUND, numerical premise UNCLEAR

For each k in Fin 3 and q from 4 through 28 supply naturals a,b with
b positive, W k q = a/b over the rationals, and

    a * pairY fastJointKernel k q ≤ cs75 k q * (b * ((16 * 2^k.val)^q * 2^200)).

pairBound_of_nat returns the Dated kernel clause. Rewrite by
fastJointKernel_eq if the target is fast. Both kernels use the same
ledger operators. Their equality cannot validate the book choice.
Regenerate or reverify all 75 inequalities on the corrected definition.
cs75_sum only gives 257 * 2220768243 = 570737438451 ≤ 572283269120
after PairBound. In particular roundedValue.getD 0 can make a missing
value cheap. The physical SourceCheck and slice obligations must
independently justify the same kernel. No numerical certificate claimed.
