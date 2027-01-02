# Start the saved signer scan at a successful HT3 root

The [physical root theorem](../src/SignHeadRoot.lean) takes the
ordered first matching pair, the original tree records at the two
chosen pointers, the signer's workspace and the 16 fixed zero words.
It follows the successful branch to `save_top` at PC `0x1018`,
then runs setup and the first paid visit through owner search or
an earlier retry. The root scan and branch cost
`successCost cols i j + 1` instructions and cycles with no HASH.

## One setup path

[Roots.start_rows](../src/SignHT3SavedStart.lean) retains the count
table and narrowing witnesses from the same execution that produced
the copied tree, saved quotient words and first scan. The previous
`start_high` and `start` interfaces are unchanged.

[SavedScan.start](../src/SignHeadStart.lean) uses those witnesses
to supply both the HT3 opening and lower count tables on that scan.
The seed costs one block. From PC `0x1018` the first scan requires
at most 55,507 instructions and 55,654 cycles, including the HASH.
Its fixed segment has a 55,524 ordinary-cycle allowance.

## First paid visit

For `r < 2^25` consecutive skipped salts followed by a selection,
`SavedScan.first` runs the [paid prefix](SignerHeadSaved.md).
The block allowance from the successful root scan is

```
r + 2 + 5375270 + seek HT2 + seek HT1 + seek HT0
  + RingRows.price (height p).value.toNat 44
```

This counts the seed, the skipped salts, the admitted digest and the
charged visit. The endpoint keeps the actual overall path as well
as the path from the paying state. `SavedScan.first_funded` and
`SavedScan.from_root_funded` retain the
[initial 722,181 offers](SignerHeadSaved.md#owner-endpoint) at the
first owner seek under these same bounds.

Only the admitted digest requires lower search continuations.
The proof still depends on the input root representation, workspace,
padding, salt decisions and lower searches. It leaves completion
after the first owner seek,
subsequent retries and the full signer budget open.
