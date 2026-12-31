# Signer imports after bypass

Use the four roots and redirects from SignerBoundary2752 at
90c049b9e. Hold the original 117 contiguous groups fixed from
SignerBypass2752 at 090ff7f46, even when pruning their members.
This gives exactly the input order required by NonceSignerRuns2752
at 793738c32. The order digest is
de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315.

## Why the grouping still works

Assign each module its position in the dependency-first order.
Replace an edge entering a skipped module by edges to the first
surviving imports along each path through skipped modules. The
rank assertion for one splice is

    theorem splice {V : Type} (rank : V → Nat) (a b c : V)
        (ab : rank b < rank a) (bc : rank c < rank b) :
        rank c < rank a

Apply strict transitivity. Induction on the skipped module's rank
now gives a finite frontier, strictly earlier than the caller.
The original boundary modules are terminals. Assigning each internal
vertex its original group index is monotone in position, so each new
internal edge either stays inside the group or enters an earlier
group. Delete same-group imports while retaining the original order
of declarations. Every new path expands into an old one, and
contracting the maximal skipped segments of an old path preserves
both surviving endpoints. This argument concerns the import graph.
It cannot replace the check for references to omitted declarations,
changed typeclass search, new private collisions or altered scopes.

## Count

Run `python3 -I -B docs/reduction/scripts/OwnerBundles2752.py manifest BLOBS window780.tsv SignerBypass2752.txt`
using the full stdout specified in [OwnerReach](OwnerReach2752.md).
Charge one canonical import line per distinct external name or
predecessor group, plus 12 B per retained module for a section.

| Scope | Members | Original import B on survivors | B added by bypass | Group imports B | Section B | Saving B |
|---|---:|---:|---:|---:|---:|---:|
| Four roots | 2077 | 108855 | 0 | 13525 | 24924 | 70406 |
| Four after bypass | 2019 | 105572 | 1718 | 13597 | 24228 | 69465 |

The bypass figure 242769 B already pays for 1718 B of longer
imports. Net bundle savings compare against those changed imports.
Charging 70406 B again after bypass would overstate savings by
941 B. All 117 groups survive. Allow 673.92 fixed CPU seconds at
5.76 per group plus unpriced checking work. No CPU saving or
security cost. Risk high until tested.

With 696485 B for the repriced SH, SR and IN2 changes, total
conditional savings are 1008719 B. The 12 B local section charge
is retained even where SR also budgets a section. The separate
130-group header route is excluded. Starting from GateVerdict2752
with SS8 excluded gives 42426514 B or 8872082 B over before other
suppliers. No credit for raw closure deletions outside this scope.

BLOBS is the [signer source directory](OwnerReach2752.md). Use SignerBypass2752.txt from docs/reduction/scripts at 090ff7f46.
