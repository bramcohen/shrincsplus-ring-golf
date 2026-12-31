# Preserving the zero twin flag through the focused search

Use the SignLogCap files at b60865b9f7, in particular ChildProgress,
ChildRootHit, ChildDescend, ChildCutData, FreshList and OwnerAppend.
This is the flag component of the traversal in
[FocusedOrders](FocusedOrders2752.md). The hypothesis is one
successful physical model on the focused hash with the indicated
frame and bank representation. There is no requirement that the
synthetic state be a reached signer entry.

## From one model to two list invariants

Use physical_lists with i = 0, Good and no overflow. Call the
two lists mapped by M.toLabel X and Y. The last conjunct is
StoppedLists at the actual root and rowTag 0. With a RowModel
and the two evaluation equalities of RowModel.ofRoot on the same
answers, use that theorem as well. Compare the two left results
of evalPhys by injectivity of some and do the same on the right.
Thus physicalLists at 2 and 3 equal X and Y respectively. If
using the auxiliary answers of ReaderFocusedExtension2752 at
ab25e6262, first transfer the root, overflow and both evaluation
results by its congruence. All physical requests still use g.

Write L for physicalLists and v for labelsOf L. Successful
gives Nodup of L j independently for every j from 2 up to but
excluding twice the height count. This includes deep frames
whose successful output is only the capped prefix. It does
not give disjointness between L 2 and L 3, which is unnecessary.
Inputs consists of this Successful, Choices, the depth word,
Menu.Table and the two degree bounds, with position entry[4320].
These last startup conditions are separate hypotheses.

## Descendants

At a seek of the child frame j with j = 2 or 3, use Running
with the constant true predicate, the Inputs above, the seek
PC and frame pointer, and c j < (L j).length. Apply
Running.rootHit. In its result retain the path to t, hit,
Progress and the count equality. In particular

    hit.run.clear : t.getReg .x26 = 0

is already part of the conclusion. Neither the later Point
nor any FieldsAt or Context is used in this projection.

Here is the induction behind the projection. In a frame k with
n = c k at a live index, Successful.atIndex identifies every
prior occupied record with (L k)[r] for r < n. At a tip the
current equality comes from Successful.request under its frozen
table hypotheses. An earlier matching pair of limbs would
encode both (L k)[r] and (L k)[n]. Encodes.unique contradicts
nodup_ne_prior. Thus noTwin and noTwinStores in ChildTwin keep
x26 zero and clear the new link word. At a deeper merge use the
ordered reply equality in the hit case of ChildFinishDeep.
The same contradiction with pairLimbs is noPairTwin in
ChildOutput. Its pairClear eliminates the found case of
Inserted.twins, leaving zero. The two step conclusions are
Frames.tip and Frames.deep, the latter only for k ≥ 4.
FrameHit and FrameMiss carry zero through the scan by register
preservation. Compose on the actual recursive path by passing
the resulting Running.clear to the next request. This explains
why a pair of lanes with equal flags alone would be insufficient.

## Root child and the append helper

Do not apply Frames.deep at j = 2 or 3. Instead take the pair
and table from the beginning of RootHit.bumpCut. The table
uses room from hit.live and the cap of L j. With hit.pc apply
atInsert as in rootExtension. Retain its Fresh witness f at
the cut u. By ChildCutData.cutKept,

    (cutKept f .x26 (by decide)).trans hit.run.clear

gives zero at u. The oldNext used in this witness has the same
form as ownerOldNext in rootExtension. This calculation needs
no AtChild. If rebuilding the append arguments without that
structure, use the remaining non-control fields of RootPair
as in RootHit.rootPair. Derive root.node directly by rewriting
with installed.node and splitting b, with reflexivity in each
case. The remaining fields follow from the installed node,
mode, rootLeft, and Progress.cursor at 1 with the original
STEP and cleared cursor. In rootExtension the proof of AtChild
by cutControl can be dropped when projecting the physical
append data. Retain the pool, slot separation, height and
Held premises for the tree fields.

For a live even half-step 2*n use StoppedLists.even. It gives
NewEntry for X at n and the opposite prefix Y.take n. At an
odd half-step 2*n+1 use StoppedLists.odd for Y with opposite
prefix X.take (n+1). The unchanged count at j identifies the
chosen item with the hit reply by getElem? and injectivity of
some. In each case NewEntry.fresh rules out a prior occurrence
on the **drawn** side. NewEntry.cap bounds the group after
insertion by 256, hence before insertion by 255 since the
added label passes its own tag filter. This is where the full
group bound from no overflow enters.

Supply the planted banks, pool, pending link, separation and
physical record data to Planted.append. Its proof invokes
bank.dual with precisely that freshness and cap. It returns
Inserted at the same cut. The following projection uses the
namespace of SignLogCapAppend2752 and raised from the reload
file.

~~~lean
theorem appended_clear {z : Site} {s t : MachineState} {d : Word}
    (a : Inserted z s t d) (zero : s.getReg .x26 = 0) :
    (raised (z.returned t)).getReg .x26 = 0 := by
  change t.getReg .x26 = 0
  exact (a.regs .x26 (by decide)).trans zero
~~~

Indeed returned writes x16, memory and PC, and raised writes
x4. If register reduction is opaque, rewrite the two register
reads with getReg_setReg_ne. No condition on the newly stored
pointer implies this flag by itself.

## Transport to the next strip

Start with SearchStart.ready.seek.twin. Between the cuts above
use the register equalities on seek, entry and scan. At a
callback cut the zero contradicts Veto even before inspecting
the response. On a resume use Restart.twins from the actual
Done and Resume, as in [the bucket audit](AuditPhysicalInterfaces2752.md).
Reload preserves x26. At exhaustion use the left register
equality of the exit path. Induction on these concatenated
segments keeps zero at every next cut. The result is conditional
on the represented path including bank separation and pending
links. It does not construct that path from isolatedStart.
