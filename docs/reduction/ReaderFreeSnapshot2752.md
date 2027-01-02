# The ordinary ask at a row-seven snapshot

Use the matched panel/copy inputs of `matched_walkView`:
`c.Matches leaf.desk`, the same tree, and the exact tape, digest,
and opening equalities at a reader atom `u`. Fix
`j : Fin (q - 4)`. Write `v` for the panel's `walkViews` at j.
Then the following statement holds.

    j ∈ row7FreeSet leaf.physical a g u ↔
      ∃ r es, Ask c.source c.tree Desk.labels j.val r es ∧
        frame r = none ∧ r ≠ padding ∧ cached r es = none ∧ ¬ Form r ∧
        snapVisibleKey v = (c.entries es, r) ∧
        tapeAt c.tape es = BitVec.ofFin (u.2.2 (Suffix.idx j))

There is a separate equivalence for the charged index.

    j ∈ row7FeeSet leaf.physical a g u ↔
      ∃ r es, Ask c.source c.tree Desk.labels j.val r es ∧
        frame r = none ∧ (r = padding ∨ cached r es = none) ∧
        snapVisibleKey v = (c.entries es, r)

For either converse, replace v by the observation of the lifted
ordinary path using `matched_walkView`. Decompose `c.path j.val`
as `((node,es),rel)`. If node is done or sign, the corresponding
snapshot predicate reduces to False. If it is ask r k, its path
equation and k and rel give the ordinary `Ask`. Apply
`row7Views_of_matched_ask` to recover the cache/frame test and the
annotated key in their original types. For the forward transport
from an ordinary ask to a snapshot, that same theorem directly
supplies the predicate and the key.

For any ordinary ask at this index, the ordinary run is live:
an ask constructor differs from every done constructor. Thus
`len_eq` gives `es.length = j.val`. This proof is on the
ordinary path before lifting the history and adding the four
padding entries. Unfold `tapeAt`, use the bound of j to select
the nondefault branch, and use Fin.ext to identify the index
with j. The matched tape is `Panel.suffix u.2.2`, whose j-th
word is the BitVec conversion of the full tape's word at
j.val + 4. Fin.ext and commutativity of addition identify this
index with `Suffix.idx j`.

Consequently a witness on the ordinary side comprising such an
ask and membership of `(tapeAt c.tape es).toFin` in
`L b (c.entries es) r` is a witness for the exact mark input
of `row7_joint_test`, at the same j. Use the key equation and
the inverse conversion between BitVec 256 and Fin (2^256).
The reverse transport preserves both the mark word and key.

The snapshot test characterizes the desk's decision to offer
row seven. The ordinary service may still have a prescribed
answer at that ask. In the narrower case where `c.ruleAt es r =
none`, the ordinary answer equals `tapeAt c.tape es` by
`Schema.service`; this premise is needed to substitute the
ordinary **reply** for the candidate **tape word**. The two
snapshot equivalences use neither a reply substitution nor
a transfer of mass.
