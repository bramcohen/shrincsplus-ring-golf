# T10. Shared proofs for the Alias29 stage checks

W17.T10, stage 2, astra-w17, 0 μG, 0 B and 0 CPU s credited.
Base bd007252f9. This is an alternative to the proof bodies in S10.
It does not change the integer recurrence, the host data or the claimed
values. Price it separately from the four-level Load rewrite.

## A single arithmetic invariant

Use natural numbers throughout. Put R = 2^720 and H = R^29 = 2^20880.
For a weight p define two operations on a word w.

* high p w = w + ((p w) <<< 20880)
* both p w = w + (((p w) <<< 720) + ((p w) <<< 20880))

Here juxtaposition of natural numbers denotes multiplication. The Lean
shift law gives high p w = w (1 + p H) and both p w = w (1 + p (R + H)).
In particular the latter multiplier is exactly Integer.pair p.

For g w = w r maintain the following invariant for any initial word w.

    roll g w n = w * r^n

At zero this is w. At the successor, normalize the old word by
FastRows.canon and apply g. Case analysis at zero and successor
proves canon v g = g v for every natural v. The induction hypothesis
then yields (w r^n) r = w r^(n+1). For the actual polynomial start at
one and run the following blocks in order.

| Operation | Weight | Iterations |
|---|---:|---:|
| high | D / 2048 | y − ty |
| high | D / 1024 | ty |
| both | D / 2048 | z − tz |
| both | D / 1024 | tz |
| both | p | n |

Apply the invariant five times and remove the leading one. The result
is exactly Integer.poly n y z ty tz p D, including natural subtraction
when ty > y or tz > z. There is no modulus, carry hypothesis or
restriction on legal keys. The same both block starting from one with
weight one gives pair 1 ^ N for the rare and broad terms.

## Transport and shared decisions

Inside Alias29.Integer.CheckSparse the target equalities are

    sparsePoly n y z ty tz p D = poly n y z ty tz p D
    sparseStep u q j k x y z tx ty tz U F = fastStep u q j k x y z tx ty tz U F
    rapid u q d U F = uncached u q d U F

Specialize the old definitions to the equal polynomial implementations.
Rewrite under the coefficient functions inside the two sums and under
unfoldKey and canon. The last equality holds extensionally at all keys,
including keys missing from a suggested table. Consequently

    Tree.test (rapid u q d U F) t = true →
      Tree.test (uncached u q d U F) t = true

by substitution. An analogous equality for broad permits a single
uniform test on each z. The test still checks the supplied values in
the kernel. There is no implication from arbitrary table shape alone.
For example a leaf storing one for the constant zero function fails.

For each pair of terminal sibling theorems first prove their parent
test on the rapid function and transport it back. For any function f
and tree t the two projection theorems have conclusions

    t.test f = true → t.left.test f = true
    t.test f = true → t.right.test f = true

For a leaf both children coincide with t. For a split use the two
projections of Bool.and_eq_true. Repeat projections to any depth if
a larger batch fits. The existing parent theorem itself can be placed
before its children, with all its old names and types unchanged.
Keep the higher Tree.join proofs and all Tree.read calls intact.
Thus the successor uses the original cached equalities and phaseNext.
No host result is trusted and no theorem imported by a caller changes.

## Trial and price

On the 110 B through F files for 07 through 28 there are 3026 terminal
q tests and 198 uniform w tests. Pairing only q siblings gives 1513
parent tests plus 198 uniform tests. This reduces kernel invocations,
not the count of tested leaves. The polynomial rewrite exchanges wide
powers and products for shifts, additions and multiplication by small
weights. Canonicalizing n also allows equal exponent arguments to
share work within a kernel check. Neither runtime sharing nor a fixed
improvement follows from the equalities.

The historical sample covers 83 files and 10496.72 clipped CPU seconds.
If one quarter of that cost is polynomial work and this rewrite halves
that part at unchanged overhead, the saving is 1312.09 CPU seconds.
At one tenth and half the saving is 524.84 seconds. Both are sensitivity
examples. Reprice with the same stage and dependency inputs before and
after, checking peak memory, elaboration and serial replay separately.
If a two-child test exceeds a resource limit retain separate tests with
the arithmetic rewrite. Do not extrapolate to the other 27 files.

## Stage test with original arithmetic

Use the original powers for the timing control. In a standalone
30-input check reducing the two polynomial implementations modulo 97,
the type checking profiler reported 54.2 ms for powers versus 104 ms
for the sparse recurrence. This is insufficient evidence for adopting
the arithmetic change. Keep the sparse branch independent.

For each stage i the functions a and b and trees t and z are already
defined using the preceding stage and the same data list. In particular
the definition of t does not use the new uniform proof. Check exactly
one Boolean per stage when memory permits.

    (z.test b && t.test a) = true

Bool.and_eq_true projects both w and q. The invariant on a path from
the root is the original test equality at the current node, with
unchanged a. The empty path uses q. Appending left or right preserves
the invariant by the projection proofs above. Write each parent once
and use that proof for its children. This induction gives the previous
names at every depth without another decision. Nothing uses tree
balance or unique keys. All original data declarations are unchanged.

There are nine stages per q on 22 inputs. This gives 198 root checks
instead of 3224 separate decisions if all whole stages fit. Combining
tests can retain more reduction results at once and can exhaust a
heartbeat or memory limit. For a size-limited variant, cut a stage
at any frontier, combine the pieces to the root by Tree.join and
use the same projections below the frontier. Evaluate the uniform
test separately in that case. The reduced number of proof terms
is exact. No proportional speedup is assumed. For example, removing
one tenth of repeated work on the measured 10496.72 CPU seconds
would save 1049.67 CPU seconds if other costs are unchanged.

## S10 frontier variant

Use S10 at 7c11bf2cf as the parent of this independent version.
For a terminal tactic chain with k positive levels of Tree.join the
proof tree has 2^k terminal equality decisions. Delete the final
split only. The new decision checks the same two child tests at
their parent, and the other k−1 joins still deliver the original
statement. The leaf case follows from the projection and join
lemmas above. No subproof name occurs inside these tactic chains.
Do not remove any named q, s, V or C declarations. Leave all 198
uniform checks alone. On the selected files the 218 chains have
lengths 1, 2, 3, 4 with multiplicities 3, 25, 15, 175, respectively.
This halves 3026 tree decisions to 1513. The exact source cut is
218 copies of the 20-byte prefix. The resulting 1711 decisions
do the same terminal arithmetic as before. This version tests
more modest memory growth than the whole-stage control.
