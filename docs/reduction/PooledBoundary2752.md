# The pooled identity and the two retained suppliers

At fd9c27ff721fab7e5b86e1c5c6ff03b93525a128 the three-provider
cut of g6elm (#629, 8296458642) exposes 17756175 raw source bytes.
Of these, 2546169 require at least two cuts. **None of that shared
amount leaves if retaining both weightedIncompleteFastDP and the
original weighted projection path.** This holds even under the
following hypothetical change to the proof of pooled_split.

## Narrow derivation

Give Uniform2754ChainPrefixProofPooledCore only the dependency
Uniform2754ChainLateProofSplit in place of Uniform2754ChainPrefixProofFinalCost.
LateProofSplit already uses LateProofCell, which provides cell,
small, the Edge price dependency and the major gate. Keep the
PooledRows names and statements. For combined unfold Edge.late,
distribute the two scale factors, and exchange the date and width
sums followed by the date and load sums. The terms at dates below
32 vanish. The remaining summand by smallBill and tableCost is
cell, hence charge. For row apply splitCell and the pointwise
direct bound before summing. No prefix census price is used.

Then keep Uniform2754LateRowParts as the other dependency of
Uniform2754ChainLateProofDpPooledCore. Remove the two small loads
by small at each active date and apply splitCell on the rest,
giving pooled_split with exactly the original three terms.
This is the existing finite sum argument. It costs zero additional
μG and needs no new case enumeration. Any downstream use of facts
available only by the deleted transitive dependency would need
an explicit replacement. Kernel elaboration has not been tested.

## How much comes back

Run python3 -I -B docs/reduction/scripts/PooledBoundary2752.py.
It uses the source headers from a Git archive and the two roots
Uniform2752CertificateReduced and Images2752. The cuts remove
HeavyInputs2752, LatePort and the four SourceLow dependencies of
Uniform2752CertificateLow. For each alternative add back the full
closure of the named supplier, including dependencies on any cut
nodes. P means DpPooledCore, I means Uniform2752LateProductFastDP,
and W means Uniform2754ChainLateProofDpWeightedCloseCore.

| Retained | Bytes restored now | Bytes restored with narrow proof | Shared bytes still removable with narrow proof |
|---|---:|---:|---:|
| P | 2626481 | 15395 | 2538791 |
| I | 3859903 | 3859903 | 158142 |
| W | 6015503 | 4629400 | 1155666 |
| I and W | 7248925 | 7248925 | 0 |
| I and W and LateDirectBillOrder | 7443242 | 7443242 | 0 |

For example, the incomplete proof independently reaches
Uniform2754ChainPrefixProofShortBook through LateProductFastDPProof
and LateProductTerminal. It also reaches Uniform2753FromInitial
through LateIncompleteBound and LateIncompleteCell.

With I and W the three-provider ceiling is therefore 10507250
raw bytes before direct replacements and adapters. With the direct
order module it falls to 10312933. This is a conditional ceiling,
not a saving. A different projection or incomplete proof must be
priced with its actual dependencies. Do not add any isolated
narrowing credit to LateAfterRegen2752 or to a combined plan.
