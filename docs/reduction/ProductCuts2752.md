# Scalar cuts and the aligned branch

Base 9b5586cc323edc13f7acf9ece4db75b94dcc9767. All estimates below
are for the existing Columns allocation.

## First fallback for the scalar memory failures

Cost **0 μG**. Remove the five eight-cell compilation units from the
critical path. Keep each as an import-only dispatcher over its eight
separate cell proofs. The scalar continuation, the radius at every
index and all statements are unchanged. This addresses peak memory,
with no serial time saving assumed. Start with 26 at width 16 and
27 at width 16, the last cells in C and E. Split the largest cell
proofs again at block boundaries. In particular the failed C checks
on lines 6108, 6111 and 6114 occur in the q=26 cell.

For a fixed block b, width u, load q and adjacent tables X and Y,
let p = checkRowStep fullLow u b q X Y. The required proposition
is (List.range (q+1)).all p = true. For a sequence of increasing
cuts starting at zero and ending at q+1, certify each half-open
interval [a,c) using CellCommon.checkRange a c p. Its local tests
are p (a+d) at d<c-a, so adjacent intervals have no shared row.
Induction using checkRange_join gives checkRange 0 (q+1) p = true.
Apply checkRange_zero at each index from List.mem_range and then
List.all_eq_true. The exact bridge type is

    {p : ℕ → Bool} {n : ℕ} →
      CellCommon.checkRange 0 n p = true → (List.range n).all p = true

The block statements thus imply precisely the original premises of
cellScalar_of_parts. In particular no candidate generator or numerical
approximation can discharge a proof obligation. Smaller modules keep
earlier cell declarations out of the expensive checks' environments.

## Aligned dependency

Both security roots reach SmallPanelComplete solely through
FinalPCellDiagAlignedMain. Deleting this edge in the static graph
removes all 110 ChainBins entries in the capsplit3 report, 14,602
serial seconds. This is conditional on specializing the assembly
to the empty aligned set. The general theorem for arbitrary aligned
sets consumes allPages, so simply deleting its import is invalid.
For A empty each aligned branch has a proof of membership in the
empty set, hence follows by elimination. No rate changes. Other
ChainBins definitions such as retained and Group.pool remain needed.

## A failed shortcut

Applying the existing first-discard price already at active count 9
instead of 10 in the single q=16, u=16 replay raises weighted fee
by 28.216727 μG. Dropping entrant count 4 alone raises it by
42.706586 μG. The original recurrence reproduced all three targets
exactly. Either change on its own exceeds the 0.808046 μG available
under the current fee ceiling. This rules out those isolated changes,
without excluding a different payment or compensating savings.

Pilot output for tags 26_16 and 27_16 contains ten modules. SHA256
over lexicographically sorted module name, NUL, source triples is
`a720da191c3878c9463ccf2e01c27fc01a617094622be7dcee2cd1281d55d1d4`.
The row cuts are 2, 5, 9, 15 and q+1. Each cell separates the
continuation and seed, blocks 0–3, 4–7, 8–10, and final assembly.

Full generation with argument all gives 89 modules, with SHA256
`47e00bee574d5fd891436ab79e0aa93f7fb93aa81a77ec6f3b0a71e9d8885166`
under the same convention. An independent source comparison checked
that all 717 public theorem names and statements, all 40 valT
definitions and the ten pilot modules match exactly. Loads below
18 keep whole blocks. Loads 18 and higher use the five cuts, adding
1,045 private interval checks. Loads 22 and higher split the cell
across five modules. The five old module names remain dispatchers.

## Removing the timed ChainBins dependency without a new hypothesis

Use the existing scalar cell to cover membership in A, so the
general proof still works for an arbitrary A. For each (k,i) let
d = Reentry.ScalarCell.scalarCell k i. Put

    M k i = repairRate k i + Load.unitCap k * d.meanRoot
    F k i = repairRate k i + Load.unitCap k * d.feeRoot
    H k i = Load.unitCap k * d.diagRoot.

Then tableRead Load.linearFee k i ≤ M k i,
tableRead Draw2754P.trueDirectFee k i ≤ F k i, and
rd k i Draw2754P.ordDiag ≤ H k i are d.bounds.1, d.bounds.2.1,
and d.bounds.2.2 respectively. In each store assembly take these
quotes in the positive branches of the three dependent conditionals.
The negative branches still use the supplied cell's bounds. This
proves the three new table inequalities by cases on membership.
At A = ∅, dif_neg eliminates the new quotes identically, proving
pointwise equality with the previous formulas. In particular the
weighted cost change is exactly 0 μG in all three columns. No claim
of unchanged prices for nonempty A is intended.

Keep the old general AssemblyStore and its legacy loose-fee consumer
intact. Use a separate scalar store namespace for the LP route
and change the B, C, V positive branches together. The original
literal certificate is already required for the other 51 cells.
This avoids assuming a receipt for any of the old aligned pages.

The static traversal on the base plus both changes drops 950 names
and adds 86, of which 84 are split cells. The reachable ChainBins
count falls from 245 to 38, with zero of the 110 timed ones left.
The only dropped Uniform2752 modules are FinalPCellDiagAligned,
FinalPCellDiagAlignedMain and FinalPProductAssemblyStore. The old
loose-fee Store remains independently available. The theorem
quotes_empty exposes all three negative branches together.
