# Boundary of the seven Product redirects

W21.87 checks the scope of WholePrune2752 at 3c1ff281c.
Its seven rewire names describe graph edges. They are
insufficient as a list of proofs affected by the removal
unless the rewrites also supply compatible declarations.
Keep the seven-cell redirect conditional.

## A surviving reference

At 6263f64d0 take k=0 and i.val=6. The old isProductCell
holds since 5 ≤ 6 ≤ 26. In RootCostV2 lines 29–33
G7_16_bankG changes the goal to Cell7_16.G7_16 and rewrites
by Cell7_16.gBankQ7_eq. The latter is proved in the removed
Cell7_16StepC from all 32 subtree equalities. RootCostV2N
also applies Cell7_16.quota7_16. RootCostV5N calls the narrow
rootCostV_7_16 on the seventh load. Removing those suppliers
without replacing these uses or changing the dispatcher leaves
a missing result even if every surviving graph path is restored.
In particular the term (by unfold isProductCell; decide) in
RootCostV2N ceases to close for this cell if the definition is
merely shrunk. ScalarAllV2 also uses cellScalar_ok_7_16.

## Exact partition to use for a repair

In Uniform2754.ChainDetailed.Product propose

~~~lean
def retained33 (k : Fin 3) (i : Fin 28) : Prop :=
  (k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨
  (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)

def redirected7 (k : Fin 3) (i : Fin 28) : Prop :=
  (k.val = 0 ∧ 5 ≤ i.val ∧ i.val ≤ 7) ∨
  (k.val = 1 ∧ ((8 ≤ i.val ∧ i.val ≤ 10) ∨ i.val = 25))

theorem trim_partition (k : Fin 3) (i : Fin 28) :
    (isProductCell k i ↔ retained33 k i ∨ redirected7 k i) ∧
    ¬ (retained33 k i ∧ redirected7 k i)

theorem trim_dispatch (P : Fin 3 → Fin 28 → Prop)
    (keep : ∀ k i, retained33 k i → P k i)
    (move : ∀ k i, redirected7 k i → P k i) :
    ∀ k i, isProductCell k i → P k i
~~~

At width index zero split the natural interval [5,26]
at 8. At index one split [8,25] at 11 and isolate 25.
The parts are disjoint since 7<8, 10<11 and 24<25.
At the third index all three predicates fail. Apply the
forward implication and eliminate the disjunction to prove
trim_dispatch. Use it with P = Columns.RootCostV only if
the new supplier proves that same predicate. If the seven
instead become aligned, prove the enlarged aligned bounds
and the new complement equivalence, and restrict the scalar
and root dispatchers to retained33. A proof for one predicate
cannot be installed as the other without a bridge.

## Reproducible scope

Run python3 -I -B docs/reduction/scripts/ReaderTrimUses2752.py
with the S sizes.tsv and WSR283 weights2.283.tsv. All eight
additional modules below are present, and their 6263f64d0
source lengths agree with S. The script checks terms and
names from the Product namespace onward. Its occurrence counts
include declarations and are not a dependency proof.

* ScalarAllV2 and RootCostV5N mention all seven pairs.
* RootCostV2 and V2N mention 7 and 8 at width 16.
* RootCostV3 and V3N mention 9 through 11 and 26 at width 32.
* RootCostV4 and V4N mention 6 at width 16.

These are audit targets beyond CellsAll, ModelCongr and
ScalarCellsA through E. In particular retaining V4 merely
for a reusable helper still requires eliminating its local
Cell6_16 dependencies. No exhaustive claim about unnamed
dependencies follows. Recheck the narrow security consumer
in the queue when the replacement route is implemented.
No extra byte, μG or time credit. Output SHA-256 with LF
adb1963011d42625aebdaecbc20f95946e84f69e2f9cb7f28079c230b9dfb8f2.
