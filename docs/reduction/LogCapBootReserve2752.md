# Expanded HT3 price in the indexed cover

## Approach and estimate

Use 7299987591 ordinary cycles and 609051 blocks in the price
premise of BootProof.paths_of_price and BootProof.returned_of_price.
This allows one PC-only price to support both termination and
the indexed cover. The guarantee on a stopped path is unchanged
except for the number of steps available.

## Proof

LivePath.priced bounds instructions by the sum of these two
prices, namely 7300596642. This is the new allowance in
Returned.trace. Add the same 55517 as in Returned.boot,
including 33 reserved steps. The resulting 7300652159
is sufficient for the front of the indexed driver. Its
remaining reserve is

    471·2^25 + 2839000000·15 = 58389137472.

The total is 65689789631, strictly below 2^36. Thus reserve_room
holds for the same indexed program. The uses of the smaller
allowance in the owner, root and lower-row front proofs only
need the enlarged allowance to fit under the interpreter limit.

## Lean cost

Retain the existing kernel comparisons, symbolic path inductions
and linear arithmetic. The three replacements affect only the
price and fuel constants. No row price or interpreter limit changes.

## Applying the measured price

For each fixed hash use the postcondition that the program counter
is 0x1010. The segment in BootProof.common_price has exactly the
two widened allowances. The implication required by paths_of_price
is then identity. Applying BootPaths.actualCover leaves only
PaidAfterBoot for the indexed cover. This composition adds no
execution steps and requires no new numeric reduction.
