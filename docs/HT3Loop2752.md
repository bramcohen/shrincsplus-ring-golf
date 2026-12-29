# One complete internal HT3 batch

[HT3LoopFull2752](../src/HT3LoopFull2752.lean) proves
`Alias29.U2752.HT3.Loop.keygen` and `.signer` for a nonroot internal
node at `full` in the two 2752 images. Each proof executes the complete
batch, including all calls required to insert new pairs. The result
selects the preceding frame and either starts the root combination
in mode two or returns to seek in mode one.

| Instruction boundary | Keygen | Signing |
|---|---:|---:|
| full | `0x15f8` | `0x5cb8` |
| right_out | `0x1658` | `0x5d18` |
| matched | `0x1508` | `0x5bc8` |
| filter | `0x16c4` | `0x5d84` |
| root combine exit | `0x1640` | `0x5d00` |
| seek exit | `0x137c` | `0x5a3c` |

## Inputs

[Input](../src/HT3LoopInput2752.lean) describes only the incoming state.
The frame in x4 differs from the root in x6, x7 is nonzero and the
hash registers have their usual values. START and END delimit r records.
USED starts at OUT and STOP gives a positive capacity C. The record
allocation accommodates r + C slots before OUT. The two child pointer
arrays follow the output allocation. Their pointers name readable,
8-byte aligned 32-byte records above the hash packet. The parent frame
precedes this frame and supplies a fitting modulus. The theorem uses
the labels and values actually read by the program.

## Loop and output

[run](../src/HT3LoopRun2752.lean) also works directly from right_out
with an existing output prefix. Each comparison or row ending consumes
one turn. A label hit first executes the [old-pair lookup](TopBatchNext2752.md)
up to COMPLETE, fixed at the original END. Reuse emits that earlier
pointer. A miss invokes [matched](HT3Matched2752.md). The reply determines
the record, twin marks and next machine state. The continuation works
for every possible reply. END advances by 32 bytes per new pair.

A new twin mark can invalidate a pointer already in the output.
[updated](../src/HT3LoopRefresh2752.lean) preserves the pointer prefix
and refreshes all flags from memory after each insertion. This refresh
is a proof operation. The actual program reads the flags during
filtering. On exhaustion or filling the array, the stable filter
retains exactly the zero-flag entries and writes the final USED.

[History.order and History.current](../src/HT3LoopOrder2752.lean)
show that the pre-filter list contains every new pointer in allocation
order and reports each record's final flag. `Batch.unchanged` preserves
aligned 32-bit words outside the hash packet, END, COMPLETE, USED,
record allocation and output allocation. The register frame preserves
the hash registers and x6.

## Price and scope

For left length L and right length R the turn bound is (R + 1)L.
With B actual calls, each consuming one block, the step bound is

```
setup + (7r + 16)(R + 1)L + (7(r + C) + 58)B + 8C + 10
```

Setup takes 10 steps for an empty left list and 11 otherwise. The
simulation budget substitutes C for B. Cycles equal steps + 147B.
[History](../src/HT3LoopCost2752.lean) records the exact actions,
reply steps and filter cost. Each new pair adds 43 instructions,
the twin scan (at most 7n + 8 for n records currently in use), and
six or seven instructions to append its pointer.

The theorems construct a lockstep oracle computation for this segment.
Deriving the input layout from the outer traversal, continuing after
the exit, and identifying the computation with a separate high-level
tree specification remain outside these results.

## Charging lookups to output pointers

[Batch.amortized_exact](../src/HT3LoopAmortized2752.lean) applies
to any existing `Batch` with the code witness `Matched.Blocks` and
the layout and modulus `Bounds`. For P pointers before filtering,
including reused pointers and those later discarded, it bounds the
same instruction count by

```
setup + 8(R + 1)L + (7r + 16)P + (7r + 54)B + 7B(B - 1)/2 + 10
```

A label miss costs eight steps. Row endings cost five or six.
A lookup that reuses an old pair costs at most 7r + 16 steps
including the comparison and append. An unsuccessful lookup costs
at most 7r + 12 and [reaches HASH](../src/HT3LoopIssueCost2752.lean)
with the right cursor already advanced. The next insertion adds
exactly one pointer. The [turn bound](../src/HT3LoopTurnCost2752.lean)
charges eight steps for the comparison and reserves 7r + 8 per
pointer for either lookup. A fresh insertion into a table of n
records takes at most 7n + 58 more steps, of which four fit in the
unused lookup allowance.

The [history proof](../src/HT3LoopHistoryCost2752.lean) sums that
remaining 7n + 54 over n from r through r + B − 1. Filtering costs
at most 8P + 10. With the original `Input`, `Batch.amortized`
bounds the insertion sum by (7(r + C) + 47)B using B ≤ C.
`Batch.amortized_cap` also replaces P by C, giving
`amortizedBudget`. These bounds hold across HASH replies and need
no additional hypothesis on the entry PC.

## Execution under a fixed HASH

[Loop.full_fixed](../src/HT3LoopFixed2752.lean) takes the same input
conditions and any deterministic HASH function. Its specializations
`keygen_fixed` and `signer_fixed` return a state, pre-filter list and
exact charge satisfying both `Batch` and
[LeafMark.Runs](../src/LeafMarkPlain.lean). The resulting execution
equality holds for every amount of remaining interpreter fuel,
including zero.

Each fresh pair executes the 13 preparation instructions and HASH
as an [exact prefix](../src/TreeLeafFixed2752.lean) of 14 steps,
143 cycles and one block. The reply path adds 18 cycles beyond its
instruction count, yielding the same 147 extra cycles per fresh pair
as above. The proof uses the selected answer when updating the table
and flags before the next comparison. It stops at the same root
combine or seek boundary as the lockstep simulation.
