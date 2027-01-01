# Mark banks at A5 call boundaries

Keep Paid and sourceBounds unchanged. The launch producer takes TopBank x.old
in addition to the boot bound. The two Kept witnesses attached_kept and
output_kept compose at the actual decoded state d, so Launch has TopBank w.

Write FlatBank base rows width s for

    ∀ i < rows, ∀ j < width,
      (OwnerCodec.bytes (Reveal.lowerValue s
        (Reveal.atN (base + 24*(width*i+j))))).toNat < 2^121 * 131

Use nextBank l s with the following parameters.

| l | base | rows | width |
|---|---|---|---|
| ht2 | 0x820000 | 21 | 54 |
| ht1 | 0x810000 | 22 | 43 |
| ht0 | 0x800000 | 21 | 54 |

All three words lie above or at 0x800000 and below 0x830000, by the
displayed bounds even after adding 16. Thus equality of memory at and
above 0x800000 transports every nextBank and also TopBank (Kept.of_frame).
For each reveal take j = width - 1 - digit, using natural subtraction.
This is in range even without a digit bound. For ht0 bank consumption
use the actual owner reveal state, since the digits at ring entry do
not determine the owner's choice.

Append TopBank z and nextBank l z to the existential stage in handedStep.
Then Entry has TopBank s and a current bank (TopBank s for ht2, nextBank
ht2 s for ht1, nextBank ht1 s for ht0), by eliminating incoming and using
the endpoint of its last step. History also returns both banks at the
ring. Retain them in Front. The separate ring-to-seek preservation proof
will need equality on these bank regions too.

ProductAt includes TopBank t on both returns and nextBank l t on a hit.
productOfReturns takes TopBank t independently and the successful Aligned
alternative carries nextBank l t. These are producer obligations. On a
successful report the actual Handoff.frame preserves the entire high
range because k ≤ 32 by Inputs.room, dst k ≤ 0x710e0, and all carry,
nonce, cursor, target and reveal destinations lie below 0x800000.
On a miss stopped_zero preserves all memory. Consequently strengthen
lowerBodyFromReport to return TopBank at treeRun as well, using the same
endpoint equalities as the count proof. For a success the intermediate
treeRun endpoint precedes reveal, so use Lower.Output.frame there.
This handles both retry exits without inferring any bank property from
a count bound or the path buffer.
