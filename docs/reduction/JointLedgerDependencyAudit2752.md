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

## Repair audit on bundle 1aac672a7d

The historical verdicts above apply to the original handoff and selector.
The replacement in `6d36b31dc26d136689bb018ecdc241c2c947f2d5` is
**SOUND on source review** for the radix and lookup identities. It
selects representatives 0, 1, 2 and 8. Both the masks route
(`buildMaskIn` and `bookProfiles`) and the exact tail route
(`blockAtoms` and the denominator in `rawTailStep`) read that selector.
The bundle also contains the 75-pair proof regenerated after this change.
Its physical comparison still takes an explicit supplier.

The replaced divisibility argument is **SOUND**. The loop uses
`c < min (before + 1) 29` and `m < 15 - f` with live support, or
`m = 0` otherwise. Here `f` is the indicator of a nonzero forced day.
Exact Python integer enumeration by
[joint_ledger_tail_divisibility.py](scripts/joint_ledger_tail_divisibility.py)
gives these measurements over both support and force cases. Repeated triples from the
support split are counted once in the middle column.

| `(before, k)` | Loop iterations | Distinct `(c, m, f)` | Maximum exponent of the explicit factor of two |
| --- | ---: | ---: | ---: |
| `(33, 29)` | 899 | 841 | 406 |
| `(18, 7)` | 589 | 551 | 410 |
| `(12, 4)` | 403 | 377 | 374 |

The enumeration evaluated the actual moduli and checked that each
divides the installed mass. For each of the three shapes the bounds
follow from the coupled loop constraints and `m! ∣ 14!`.
`Uniform2752InteriorJointTailExact` and its three dependencies passed
the pinned Lean 4.33.1 kernel with `tools/build.py`. Measured from
an empty local module cache with one Lean thread and `/usr/bin/time`,
the check took 13.19 seconds wall time and peaked at 447,004,672 bytes
of process RSS on the shared Mac. `exactTail` lists only
`propext`, `Classical.choice` and `Quot.sound`.
`Uniform2752CertificateJoint.buildTailIn_tailExact` applies it to
the installed inputs by the three cases on the block index.

The leaf stays open. `source_check_dates_and_ledgers` has no
declaration on this bundle. The direct route needs
`SourceCheck.first` and `SourceCheck.other` for the common placement
and menu selected before the case. The canonical route needs
`LedgerTests jointLedgers`. The smallest remaining concrete pieces
of that route are the site cap and successful core packing, the
quiet and loud tail payment against the same canonical allowance,
the matching guarded forced operators, and the first and ordinary
dispatch constructors. These feed the `paid` and `rows` fields.
The product comparison additionally requires the physical
price embedding and first-block front soundness.

The relevant shared build roots for the two repaired pieces are
`Uniform2752InteriorJointTailExact` and
`Uniform2752InteriorJointLedgerBuild`.
