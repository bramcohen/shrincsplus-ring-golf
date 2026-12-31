# One proof for each block of the nine Trim supports

Use ShrinkTrim2752 at c62a59a2c and the nine supports of
[RimRouteFold](RimRouteFold2752.md). This reduction also works
with the original supports. It replaces only the repeated leaf
proofs. Preserve the tree, slot boundaries and panel checks.

## A checked list

Fix n,w,A,T and D as in Fusion.Direct. Use a list B of pairs
(z,s) of Job and natural pruning offset. Define

    support B = B.map Prod.fst
    ok B = B.all (fun (z,s) => Direct.pass n w A T z s)
    answer B c h = (B.map (fun (z,s) =>
        Direct.single n w A T z s c h)).sum

The common theorem is

    ok B = true → Chain n w A T D (support B) (answer B).

For safety a member of the support has a preimage in B.
At that preimage use List.all_eq_true and the first conjunct
of pass, namely allowed at this same shelf. For the result
at c,h rewrite the sum on support by List.map_map, then
each value using Direct.single_eq at its own successful
preimage. Formally use List.map_congr_left on B, retaining
each pair before projecting. The two lists of summands now
agree, hence so do their sums. No uniqueness of z is needed.
Two occurrences may even have different valid offsets.

## Instantiation

At position a with length m take the m consecutive jobs of
the indicated support beginning at a and zip them with the
m old offsets in order. Preserve n=34, w and the depot table,
A=56 for late and 179 for early, and the original demand.
Use one kernel test of ok per block, with a split into two
sublists and List.all_append if necessary. Keep the name
certified for the application of the common theorem and the
names support and answer for the two projections. Retain
the axiom reports on the new theorems. The old tree still
uses Direct.append. Its result now associates addition within
the leaf according to list sum. At every c,h this is the
old answer by associativity and zero identity. Keep the final
panel tests at these new definitions.

Check the length and starting position against the previous
block's end. The nine root concatenations are exactly their
corresponding support lists by take_append_drop at each boundary.
Retain the root equality proof or check the list equality by
a kernel decision if definitional reduction is too expensive.
This validates coverage even if a constant producer returned
a truncated zip. The proof of Chain itself never relies on
the producer being correct.

## Price

Run `python3 -I -B docs/reduction/scripts/RimTrimFold2752.py`.
SHA256 of stdout with LF is
`bff1a99c0805a5eb4d5ba11446aaf49e990ad956ed8bdac5aaa76fbadc387eec`.

The [inventory](scripts/RimTrimFold2752.py) checks the ordered
pattern and endpoint indices against allClaims, consecutive
block boundaries, and the offsets in pass versus single.
There are 448 six-job blocks, six four-job blocks and one
two-job block, 2714 jobs in all. Their 455 files total
1280684 B. The counted declarations, Direct applications and
axiom probes total 947121 B excluding comments, namespace
scopes, options and file headers.

| Direction | Δ μG | Δ B | Δ s | Risk |
|---|---:|---:|---:|---|
| neutral | 0 | −735121 | +15 | high |

Budget 400 B per block using a shared slice function and
30000 B for the generic theorem, root adaptations and extra
reports. Allow 15 seconds for indexing and the extra folds,
about 2.7 ms per job twice. The kernel still checks the same
2714 predicates. This assumes shared support slices, with
no repeated evaluation of the full job producer in a leaf.
Do not also charge new rightNNNN projection costs in leaves
already rewritten this way. Relative to the 40% scenario
of SourceStructure row 2 on the entire 1280684 B, at least
222847 B are incremental. No saving from a new bundling or
a shorter namespace is included.
