# The second pair in frame 256

[Group.append_pair](../src/HT3LaunchAppendPair2752.lean) runs the
lazy pair handler with any number of older records satisfying
`Matched.Table`. It takes 43 instructions and 190 cycles to hash the
pair and write a fresh record. The scan then costs `scanSteps v n`
instructions and cycles. For one older record, `PairAppend.price`
reads the old limbs in the state before insertion.

| Comparison with the reduced reply | Scan and return | Effect |
| --- | ---: | --- |
| Low limbs differ | 9 | New flag clear |
| Only high limbs differ | 11 | New flag clear |
| Both limbs equal | 12 | Both flags and x26 set |

After a [frame 64 miss](HT3LaunchLeftCompare2752.md), the frame 256
packet contains header `0x3200`, the original tree word, the two
reduced limbs from the nonce-one tip reply, the live words at
`0x4bbcb8` and `0x4bbcc0`, and two zeros. [Return256.record](../src/HT3LaunchReturn2562752.lean)
reads back the reduced pair reply and child references `0x4bbb70`
and `0x4bbcb8` at the new slot `0x48f470`. END becomes `0x48f490`.

[Waiting128](../src/HT3LaunchWaiting1282752.lean) tracks the right
label from frame 257. It and the new left label are both zero, even
on a twin. [Return256.up](../src/HT3LaunchRefill1282752.lean) executes
the 25 instructions through the next match. Frame 128 has STEP 2,
CUR `0x48f818`, header `0x10003200` and one older record. Its next
slot is `0x3c3050`.

## Both loader paths

[AfterAppend.cost](../src/HT3LaunchAfterAppend2752.lean) counts from
the frame 64 decision. Each path adds two HASH blocks and costs 294
cycles more than its instruction count.

| Frame 64 | Destination | Keygen / signing PC | Instructions |
| --- | --- | --- | ---: |
| Match | Resume 520 after first tip | `0x13c4` / `0x5a84` | 212 |
| Miss | Pair 128 before HASH | `0x1508` / `0x5bc8` | 293, 295, 296, 297, 298 or 299 |

[The loader theorems](../src/HT3LaunchAfterAppendLoaded2752.lean)
reach 380,739 cumulative HASH blocks with the same fixed HASH function.
Signing retains all 389,340 mark witnesses.

| Theorem | Maximum instructions | Maximum cycles |
| --- | ---: | ---: |
| `keygen_after_append64` | 29,278,073 | 87,100,454 |
| `signer_after_append64` | 31,228,065 | 89,051,682 |

The next steps are the sibling of tip 520 on a match and the
frame 128 pair HASH on a miss.

## Ordered HASH calls

[AfterAppend.calls](../src/HT3LaunchAfterAppendCalls.lean) identifies
both inputs to the interpreter in order for either loader. On a miss,
the first packet uses nonce one and the second contains the reduced
reply to that first packet. On a match, frame 520 starts with nonce
zero. The tip headers below give the frame word before the nonce and
high limbs are added.

| Frame 64 | First packet | Second packet | Low 12 bits in order |
| --- | --- | --- | --- |
| Match | Pair 64, `0x20003200` | Tip 520, `0x83100` | 512, 256 |
| Miss | Tip 512, `0x3100` | Pair 256, `0x3200` | 256, 512 |

`AfterAppend.tags` checks the low bits on the serialized one-block
queries themselves. [CallTrace.path](../src/HT3LaunchCallTrace.lean)
states that for any remaining fuel, the rest of the call list is
exactly the list from the destination state. This covers all scan
lengths without assuming any particular HASH answers.

## Readout from the initial states

[Group.keygen_readout and Group.signer_readout](../src/HT3LaunchImageCalls.lean)
locate these two packets in the call list of each image at
`CYCLE_LIMIT`. The list splits into the calls made up to the frame 64
decision, the two packets, and the calls from the destination with
the remaining fuel. The initial prefix costs 380,737 blocks. Its
number of queries is left open.

`ImageReadout` proves `q.1 = 0` for each of the two packets in that
list, with the ordered tags above. It makes no claim about the size of
other queries.

## Status path after the decision

[addr_of_one](../src/Uniform2754QueryAddress.lean) uses
`q.blocks = q.1 + 1` to get `q.1 = 0` and `addr q = q.2.toNat`.
[afterAppend_off](../src/HT3LaunchAfterAppendStatus2752.lean) applies
[header_outside](../src/Uniform2754StatusPathCore.lean) to both low
twelve-bit tags, 256 for the tip and 512 for the pair.

`AfterAppend.cleanRuns` gives `CleanRuns m.image h Off z w k` for
both loader modes. Unfolding `PathAll` gives exactly the
`OracleComp.construct` predicate of `AfterAppend.clean`. For any
remaining fuel, a clean continuation at w gives a clean run from z.
`keygen_clean_after_append64` locates the interval between the
380,737-block and 380,739-block prefixes of the keygen run.

This covers the two requests after the frame 64 decision. It leaves
cleanliness of the earlier prefix and pairwise distinctness of the
launch queries separate. The shared status definitions and this
segment build without generated tables.
