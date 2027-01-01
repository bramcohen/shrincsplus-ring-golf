# Retaining the leaf decisions in Alias and Load

At cae8a714ff use Alias29.Integer and the existing Tree.join
in Alias29AdjustedTree. Here is the exact two-level interface.

    theorem testFour (f : Nat → Nat) (t : Tree)
        (hLL : Tree.test f t.left.left = true)
        (hLR : Tree.test f t.left.right = true)
        (hRL : Tree.test f t.right.left = true)
        (hRR : Tree.test f t.right.right = true) :
        Tree.test f t = true

Join hLL with hLR at t.left and hRL with hRR at t.right.
Join the two results at t. This works even if a path reaches
a leaf early because left and right then return that leaf.
No distinctness or balance assumption on the data tree is needed.

For a block of height h label the goals by words of length h
in L and R appended to its root path. At height zero use the
original decision. At a successor split the words by their first
letter, apply the induction hypothesis to the two suffix families
and use Tree.join. Thus the multiset of closed decisions is
identical, even when two words select equal data. This induction
concerns the proof syntax only. It gives a direct generation rule
for every concrete h without a new Lean definition.

Keep the signature of the block root. Emit by followed on a new
indented line by h copies of `apply Tree.join <;> ` then
`decide +kernel`. Keep the old joins above blocks. Use the
smaller of the cap and local depth and never cross a module
boundary. For example a local tree rooted at LL still supplies
q1LL. Keep all top checks including q4 in Alias29Check28D,
all summaries, axiom reports and consumers unchanged.

## Reproduction and price

Run `python3 -I -B docs/reduction/scripts/ProjectionTrees2752.py sizes.tsv SRCcae`
on the frozen S manifest. It checks each header, path and proof,
counts all nodes in each complete local tree, and rejects other
path-name occurrences in the selected files. Ordered input digest
9646ea4cba8ccedcbbb0d416f7771882696924348d54d288919b55756cda56fe.

| Family | Trees | Nodes | Decisions | Original B | Saved cap 2 | cap 3 | cap 4 | cap 5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Alias | 206 | 5918 | 3062 | 527601 | 400018 | 465197 | 496467 | 500347 |
| Load | 69 | 7211 | 3640 | 772946 | 580727 | 678349 | 726509 | 749675 |

Use cap 4 for Alias, hold 19467 B and keep SS17 at 477000 B.
Use cap 3 for Load, hold 20349 B and replace SS16 by 658000 B
for 40000 B incremental. Both spend 0 μG with zero CPU credit.
Risk high. Check final external references before suppressing
local names. Queue peak memory and heartbeat tests for the 16
and 8 decision blocks. Reprice at smaller caps or keep original
proofs if needed. This assumes all Load checks remain. Deleting
that family supersedes its entire line including the increment.

SRCcae is the src directory at cae8a714ff.
