# Proof source and conditional writing budget

Of [ResidualMix](ResidualMix2752.md)'s 34,217,416 hand or unclassified bytes,
31,455,129 have source and 2,762,287 are extrapolated. Of the former,
22,003,981 match the same module blob on main at
`7eb47ddebe0ef098ff0499388ae765d7e6012c25`. The other 9,451,148
split into 4,909,435 additional written, 4,318,871 signer, 218,128
historical S and 4,714 recovered bytes. A mismatch includes revised
versions of a module. This measures availability of text only.
[BranchCoverage](BranchCoverage2752.md) separately tracks proof completion.

## Ten largest existing families

Each cell estimates bytes removable in isolation after multiplying each
file's lexical saving by its residual allocation divided by source bytes
and rounding down. A zero means the screen found no saving. No gate
credit is taken. The columns overlap.

| Family | Allocated B | Private rename | Private inline | Repeat | Broad rename | Broad inline |
|---|---:|---:|---:|---:|---:|---:|
| SignLog | 5285625 | 7453 | 39204 | 17097 | 45664 | 73956 |
| FinalP | 1600167 | 4991 | 11210 | 33013 | 31499 | 41876 |
| OrdinaryHistory | 1038201 | 0 | 0 | 0 | 8363 | 27712 |
| LargeFirst | 908358 | 53 | 482 | 0 | 14375 | 29331 |
| ChainRepair | 896124 | 97 | 1181 | 1051 | 5130 | 24265 |
| ChainRadius | 801584 | 8 | 196 | 673 | 16938 | 56370 |
| Top2752 | 782058 | 988 | 2654 | 2233 | 15254 | 14488 |
| HighSource | 700340 | 64 | 515 | 462 | 7670 | 31940 |
| TransportBottom | 615854 | 121 | 1596 | 770 | 3947 | 13747 |
| InteriorBand | 571148 | 166 | 3041 | 0 | 4616 | 16248 |
| Total | 13199459 | 13941 | 60079 | 55299 | 153456 | 329933 |

* Sol-ready mechanical trials in every nonzero rename column require a
  resolved name map, collision checks, preserved public entry points
  and rebuild. Private names longer than eight characters get unused
  file-local v-number names. The broad trial instead uses five bytes
  for names longer than eight with one scanned declaration globally.
  Count only occurrences in the declaring file for both trials.
* Inlining needs a checked term transformation. Count private theorem
  names seen twice locally or globally unique theorem declarations
  with two lexical occurrences in the entire snapshot. Keep the
  complete proof and reserve 24 bytes for binders and application
  per eliminated header. Explicit lambdas can exceed that allowance.
* Sharing needs design. Keep one copy per family of each equal normalized
  statement and tactic body after dropping the name. Price each later
  body at 32 bytes for the call if shorter. Namespace, variables, imports
  and tactic context must agree before replacing any proof.
* Extra dead-pass credit is zero throughout. The base already transfers
  the 12.6/46.7 dead cut on core and eligible support. Direct additions
  without that discount need a fresh reachability pass on the linked roots.

The scan recognizes simple column-zero declarations and indented
continuations with `:= by`. Strings, nested comments, notation, overloads,
attributes and generated declarations can distort lexical counts. Neither
the global minifier estimate nor these local trials may be added to the
other. The raw unscaled columns follow the scaled columns in replay.

## What would fit

Even zero bytes for new proofs leaves 55,393,097 B, exceeding 33,554,432
by 21,838,665. A conditional 2 MiB reserve requires removing 23,935,817 B
from existing allocations first. Then each of the 2,120 charged stage-4
rows gets **989 B**, with 472 B spare. Excluded audit and zero rows get
zero. This is a planning constraint. The paper tariffs are empirical
forecasts, not lower bounds on proof length.

At four times that budget or more, all 69 rows 6.1.3.2.1 through
6.1.3.2.69 cost 7,023 B each. The following 19 rows cost 5,266 B each.

6.2, 6.2.2, 6.2.2.5, 6.2.2.5.4, 6.2.2.5.4.1, 6.2.2.5.4.1.1.3.1, 6.2.2.5.4.1.3.1, 6.2.2.5.4.1.4, 6.2.2.5.4.1.4.2.1, 6.2.2.5.4.1.6, 6.2.2.5.4.1.6.4, 6.2.2.5.4.1.6.4.6.1, 6.2.2.5.4.1.6.4.7.1, 6.2.2.5.4.1.7.1, 6.2.2.5.4.1.8.2.7.1, 6.2.2.5.4.1.8.2.7.2, 6.2.2.5.4.1.8.3.1, 6.2.2.5.4.2.1, 6.2.2.8.2.

Run `python3 -I -B docs/reduction/scripts/ProofBudget2752.py DIR --rows`
with the ResidualMix inputs, `main-files` from `git ls-tree` on the pinned
main src tree and `hand-src/MODULE.lean` for every all-commands blob.
The row output gives ID, forecast, cap and tariff. Omit the flag for
the fourfold exceptions only.
