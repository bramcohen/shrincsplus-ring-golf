# The saved HT3 opening in a paid signer visit

[SavedScan.through](../src/SignHeadThrough.lean) takes the live scan
with the actual top tree, its two saved quotient pairs, the count
tables and the static payload. It follows the fixed HASH through
`r` consecutive skipped salts and the next paid digest. The
[ordered query list](../src/SignHeadAdmitted.lean) includes all
`r + 1` digest queries, each with one block. The scan uses at most
248 ordinary cycles per digest before HASH charges. The selected
scan still has the original count tables, high memory and copied
tree, including both HT3 quotient pairs.

## Owner endpoint

The remaining lower searches supply the same `Searches` predicate
used by [SignLoadedVisits](../src/SignLoadedVisits.lean), only for
a scan taking the paid branch. The charge from the live scan is
bounded by

```
r + 1 + 5375270 + seek HT2 + seek HT1 + seek HT0
  + RingRows.price (height p).value.toNat 44
```

A reached endpoint includes the actual path from the live scan and
a separate path from the paying state at PC `0x13c0`. It is either
an earlier retry or a first owner seek with the salt and path
records. Closed execution has no endpoint obligation.

`SavedScan.through_funded` gives a `FundedReceipt` with the same two
paths and block bounds. On the owner branch it reads 722,181 offers
from the low half of `0x100010`. An earlier retry skips initialization
and carries no credit claim. The [head route](../src/SignHeadRoute.lean)
and [lower calls](../src/SignHeadCalls.lean) pass the
[owner setup](SignOwnerOfferRoute.md#initial-offer-credit) result
alongside the preserved input words. `SavedScan.forget_credit`
recovers the original receipt without changing either path.

[SavedHead](../src/SignHeadPaid.lean) retains the selected HT3
opening at the precise HT2 entry of those records. The saved data
and the physical handoff give the three top bounds needed by
[HeadTrail.Inputs](../src/SignHeadLimits.lean).

| Input | Strict upper bound |
| --- | ---: |
| Leaf nonce at field 137 | 5 |
| Opposite quotient at field 139 | 2^62 × 190,214,365 |
| First sibling before division by 55,304 for field 143 | 131 × 2^120 |

[Blank.initial](../src/SignHeadOpened.lean) proves the 16 fixed
padding words are zero at image entry. The theorem still asks for
them at the top tree. The scan and decoder preserve them to the
start of the walk. For the ten fixed fields, only the three lower
nonce and first-sibling bounds remain. `SavedHead.sources` also
requires the owner input frame, earlier slots and the actual owner
opening. Successful tree construction, startup of the combined
scan and execution after owner search are separate obligations.
