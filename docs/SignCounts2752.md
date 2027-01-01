# Both startup count calls in the 2,752-byte signer

## Failure-log signer

[Startup.start](../src/SignLogStartupCounts2752.lean) reaches
HT3 in four instructions with the loaded key and message. On
return to `0x1010`, a zero in x10 reaches failure in five cycles
including HALT, with no additional compression.

On a nonzero return, the chosen tree supplies the workspace,
source records and token selection. [The control-flow check](../src/SignLogStartupCode2752.lean)
covers the tree copy, both divisions and the count routines.
It checks both successors of each branch, the stored return
address during calls and the code at each reachable fetch.

The selected path from `0x1010` through the second count return
at `0x1114` takes at most 51,861 instructions and 51,879 cycles
with no HASH. The resulting state contains all 822 saved records,
the tokens and both count tables. It preserves the count word at
`0x58200` and all 26 failure entries.

`Startup.to_counts` still requires the execution of HT3 between
the call and dispatch. Only a nonzero return needs a chosen tree
and preservation of the log count through HT3.

## Count tables

[SignCounts2752.lean](../src/SignCounts2752.lean) checks both calls from
[the startup routine](../generators/sign_image_2752.py) and the 47 words
at their common destination, PC 5216, against the signer image. Each
call site executes four argument loads and a JAL. The proof reuses
`dpI_run` and `rows_run` from [the DP row proof](../src/Alias29DpRows.lean)
and checks the return through x1. Keeping the row invariant through the
return gives the zero padding as well as the count values.

`Alias29.U2752.Signer.Counts.run` starts at PC 4332 and assumes zero
memory words in the two-table workspace `[0x10000, 0x40000)`. The result
bounds both steps and cycles by 36,154. The following bounds include
the five instructions at the call site, the six instructions of
initialization and the return.

| Table | Base | Width | Maximum sum | Row bound | Whole call bound |
| --- | --- | ---: | ---: | ---: | ---: |
| HT3 | `0x10000` | 43 | 397 | 16,505 | 16,517 |
| HT0 | `0x28000` | 54 | 435 | 19,625 | 19,637 |

At the narrowing setup both PC and x1 are 4372. `Done.ht3` and
`Done.ht0` give `DpInMem` for both tables. `Done.pad` gives zero for the
42 words beginning at 147632, just before row 10 of the first table.
These supply the subtrahends for sums below 42 when removing the
disallowed leading digit from the HT3 left half.

`Done.regs` preserves every register outside x1 and
`Alias29.Images.Dp.leafClob`, including x2. `Done.frame` preserves all
memory words outside the workspace, including the key and message,
the saved tokens, the state at `0x18d0`, the saved top tree, both history
tables and the image data. The earlier startup code must still supply
the zero workspace at PC 4332.
