# Conditional paid-row composition at 2,752

## Approach

For each paid witness, fix three intermediate predicates for the
HT1, HT0 and owner starts. Each can capture the original scan,
selection and decoded coordinates. Use one common failure cut at
the incremented indices. A successful issue stops in the owner segment.

## Estimate

The four pairs in section 4 of `Uniform2754WorkerThreeLogTermination2752.md`
on `bramcohen/greimela-73-census` sum to 8,924,590 blocks and 2,773,897,842
ordinary cycles. This fits the paid allowance with 75,410 blocks and
56,102,158 ordinary cycles left.

## Proof

Bind the rows in launch order. If a row has reached the common cut,
use a zero-step continuation and weaken it to the suffix allowance.
A closed segment already accounts for every executed instruction.
Weaken the resulting segment once to the round paid allowance.
Entry and scan admit the same weakening from their individual estimates.
