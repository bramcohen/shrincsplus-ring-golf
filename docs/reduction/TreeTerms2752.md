# Tree seed projection and cost predicate

Continue [FoldHeader](FoldHeader2752.md) at 2a67063e7. In the new
Alias29TreeTerms import Alias29TreeCoef and keep the original opens
of TreeField and TreeCoefRun for the two definitions below.

```lean
namespace Alias29.Images.Tree
noncomputable def seed128 (sk : SecretKey) := sk.extractLsb' 128 128
end Alias29.Images.Tree

namespace Alias29.Images.FieldTree
def Cost (c : ExecCost) (K B : Nat) : Prop :=
  c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧
  c.blocks ≤ B ∧ c.calls = c.blocks
end Alias29.Images.FieldTree
```

Keep TreeField importing TreeCoefRun, which now imports TreeTerms.
Remove only the two old definitions. By unfolding, the extracted
bit at each position i below 128 still comes from 128+i. The two
words read by seedAt cover the ranges 128 through 191 and 192
through 255 as before. The cost bound uses the actual block count
in its cycle term. In particular the separate upper bound B does
not replace that count. All three projections of the conjunction
remain definitionally equal, including equality of calls and blocks.

In SrShared and TreeFold replace TreeCoefRun by TreeTerms. Keep
TreeCoefRun available in TreeFoldPost on the execution path. In
SrLeafValues, JointDefinitions and Top2752Leaves replace TreeField
by TreeTerms. In the graph the single JointDefinitions change is
represented at three clients. The record projection G.seedAt in
the grid sources is unrelated to the machine lemma Tree.seedAt.

Run `python3 -I -B docs/reduction/scripts/TreeTerms2752.py DIR REPORT`
with the FoldHeader inputs. The 19 lines have SHA256
`b978aadf606e08b5d462049a36067f40a4eca423ef27700d310f494ecee9fbe9`.
The new module is represented by its sole input. The difference is
23,529 program bytes and 4,703 support bytes before charging its
source and the five import deltas. Check the execution and scan
clients and confirm the actual roots still exclude TreeField.
