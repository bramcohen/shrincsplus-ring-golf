# Conditional scalar block extraction

Step 3 of ScalarSplit2752 at 16c189109047fdb624c0393bff3dd8b29800af67,
with composition audited in ScalarSplitAudit2752 at
dde5e7e8ed86eb04639bdb8eee403c8d90e885d0. Source for this extraction
is the whole-cell trial ef4b2500eb4d308cf51a2b24e04eb9c177b181bf.
This generator alone does not supersede any trial.

Run `python3 -I -B docs/reduction/scripts/ScalarFine2752.py 26_16 27_16`
to check and print the planned file digests. Stdout SHA256
8a3409faa494f97acb3218a1f458d1b49ea80d4afe660465c157317b527d4089.
Select only cells requiring a finer split. Use --write on the
whole-cell layout plus this generator, then --check with the
same keys. Give the complete set of selected cells in one call.
All sixteen keys together, in any order, give SHA256
d7fb715033ec28dc7196145a231a1315642319c4ee204184eabca1183f960c20
for the full 225-line planning output. No such bulk trial is needed.

The original piece name becomes the join. Append Val for valT
and seed, Block0 through Block10 for each step, and Radius for
the root and radius comparisons. Each theorem keeps its own
axiom command and each target has a new measurement comment.
The generator removes the separating blank lines introduced
between individual block files, restores declaration order and
checks every byte of the original core. It also checks that the
fourteen decisions and single table remain and that the join
contains no decision. Both parents and ScalarAllV2 continue to
refer to the same names. Their dependencies change when a piece
changes, so verify that their queue runs are fresh as well.

Planning succeeded on all 16 cells. This verifies the source
transformation only. Use the same per-target queue criteria as
ScalarPieces2752. A failing single block or Radius needs separate
handling under step 4.
