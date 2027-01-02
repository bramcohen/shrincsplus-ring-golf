# Transpose the last two FullLow shapes and group centers

W21.65 concerns the 677.17 and 545.98 CPU second bodies of
FullLowShape4 and FullLowShape5 in WholeIsolated2752 at b5249597a.
This is separate from the tree source cut W21.55. Keep the same
key trees, col4, col5, fullLow, bounded768, lift768 and public
template theorems. Use the Product files at 315d20a4c throughout.

For a quadruple (a,b,c,d) write A = a + 2^768 b and
C = c + 2^768 d. The signed expression checked at (k,m) is

    ∑ v A^k C^m = ∑_A A^k (∑_{leaf with center A} v C^m).

Fix m first. Form the inner sums only once per m, including
the zero center. Store them with their centers, then vary k
from zero through 28−m. Skip zero inner sums. For k positive
also skip A = 0. This last shortcut would be invalid at k = 0
since 0^0 = 1. Never take the absolute value of an inner sum.

## A checked regrouping

In Uniform2754.ChainDetailed.Product use the following proposed
interface. Atoms carry the tree index, the two entrant digits
and the signed weight. Groups carry the two center digits.

~~~lean
abbrev CenterAtom := ℕ × ℕ × ℕ × ℤ
abbrev CenterGroup := ℕ × ℕ × List CenterAtom

def centerBase (x y : ℕ) : ℤ := (x : ℤ) + (R768 : ℤ) * (y : ℤ)

def centerOK (d : ℕ) (t : KeyTree) (g : CenterGroup) : Prop :=
  ∀ e ∈ g.2.2, e.1 < 2^d ∧
    KeyTree.get d t e.1 = (g.1, g.2.1, e.2.1, e.2.2.1)

def centerPut (d : ℕ) (u : IntTree) (g : CenterGroup) : IntTree :=
  g.2.2.foldl (fun w e => IntTree.addAt d w e.1 e.2.2.2) u

def centerInner (m : ℕ) (g : CenterGroup) : ℤ :=
  (g.2.2.map fun e =>
    e.2.2.2 * centerBase e.2.1 e.2.2.1 ^ m).sum

def centerSum (k m : ℕ) (gs : List CenterGroup) : ℤ :=
  (gs.map fun g =>
    centerBase g.1 g.2.1 ^ k * centerInner m g).sum

theorem center_correct (d k m : ℕ) (t : KeyTree) (u : IntTree)
    (gs : List CenterGroup) (ht : KeyTree.wf d t = true)
    (hg : ∀ g ∈ gs, centerOK d t g)
    (hu : gs.foldl (centerPut d) IntTree.zero = u) :
    IntTree.eval (polyEntrant768 m) d t (scaleTreeCenter k d t u) =
      centerSum k m gs
~~~

Strengthen the fold invariant to any well-formed initial tree w.
The result is well formed and evaluation at polyQuad768 k m
is evaluation of w plus centerSum. For one group induct on its
atoms, generalizing w. IntTree.eval_addAt with the bound in
centerOK preserves wf and adds exactly v · (A^k · C^m) by the
key equality. Commute A^k to the left and distribute it over
the remaining sum. The empty case adds zero. Induct on groups
with the one-group result, combining by associativity. The zero
tree is well formed and evaluates to zero directly. Rewrite by
hu and apply scaleTreeCenter_eval to finish. Multiple entries
for one index and repeated center groups are both harmless.

Generate the groups as data from the collapsed tree, enumerating
leaves with their indices and grouping by the first two digits.
Use the same materialization route as FullLowDefs. Independently
check hg by List.all on groups and atoms with numerical equality
on all four digits. Check hu by structural comparison with the
actual col.2, distinguishing zero, leaf and node and comparing
integer weights exactly. Soundness follows by induction on the
first tree and cases on the second. Retain even a zero leaf if
present, since a leaf of weight zero differs structurally from
an absent subtree. This check pays for the scatter once. No
soundness claim rests on the generator or the sorting order.

## Reconnecting the original results

For fixed m first map groups to pairs (A,centerInner m g).
Evaluate each k by a fold with the two skips above. By induction
on the groups, distributing addition and using zero_pow for
positive k only, the result is centerSum. Check bounded768 and
equality to the original lift768 as in checkCenterRow768, now
with m fixed and k ranging over List.range (29−m). For each
k < 29 and m < 29−k one has m < 29 and k < 29−m. Extract that
entry by List.all_eq_true, rewrite the integer equality with
center_correct and reassemble checkCenterRow768 by the same
list lemma. Apply collapsedRows768_of_parts with the original
wf and col checks. Keep template_eq_of_collapsedRows768 and
both fullLow_template_eq statements untouched. The original
digit bounds are still checked individually.

## Arithmetic replay

Run python3 -I -B docs/reduction/scripts/ReaderCenter2752.py.
Use the ReaderKeyTree2752 reconstruction at W21.55. The weight
is the four forward differences of amountAt with id, zero off
the box, hence the alternating sum over sixteen corners by
distributing the differences. This is quickDiff in Alias29QuickDiff
and the signed part of packedCode in ShrinkSmallPlane2752.
The 36-bit halves are split into 18-bit digits before evaluation.

| Shape | Leaves | Centers | Leaves with A zero | Inner terms | Old outer terms | New outer terms |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 2282 | 860 | 722 | 66178 | 992670 | 373694 |
| 5 | 1943 | 775 | 616 | 56347 | 845205 | 336719 |

All 435 values per shape matched the individual signed expansion
and lay in [0, R768^(k+m+1)). Maximum bit lengths were 21913 and
21927. SHA-256 in m then k order, 96(k+m+1) little-endian bytes
per value, was respectively
49d66ae4236ff0559db41eee8ac67097671ed08adcb2897063b88e570009689c
and 35b41942210285ea33f4f8ecc1334d082659d6ec908cf9d0fba6eb53f93f3e37.
This compares the regrouping to arithmetic reconstructed from the
planes. It does not extract the compiled bank or run Lean.

## Price

Keep two jobs and their original launch charge. Reserve 30000 B
for the generated grouping, scatter comparison, proof and row
interfaces beyond W21.55. Attributing two thirds of each body
to outer terms and scaling by its own count gives 500.48 CPU
seconds saved. Reserve 100.48 s for the new group checks, changes
in operand size and integration. The sensitivity is −400 CPU s,
0 μG. At zero displacement the overhead costs 100.48 s. The
inner counts price one precomputation per m, replacing the old
one per k. If the kernel repeats these across k, reprice.
No measured credit. If both jobs remain isolated and the full
saving materializes, work plus compulsory idle falls by 800 s.
Do not book that as an additional CPU saving. Recompute peaks
and dependencies before applying any idle estimate.
