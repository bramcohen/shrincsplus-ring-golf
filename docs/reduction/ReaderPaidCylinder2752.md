# Successful paid search cylinders and separation from actual misses

This supplies the three paid fields for VisitSelector2752 and
ReaderStepCensus §4.2.1.2.1. Use astra-w17 a4561e219 R3uCalls2752
and dependencies. The witness starts at the first seek, after
the builder and its setup. The builder's observations are represented
by the fixed Tri. The search observes the full answers in its own
address block, including callbacks. The initial HT3 field, the
production of TaggedLeaf from actual endpoint answers, and the
owner field are separate.

## 1. Statements

Use R3uVisits opens, plus the following. All declarations below are
paper targets. Work noncomputably with classical membership.

```lean
open Alias29.U2752.LogHeap.Logical (H₀)
open Alias29.U2752.LogHeap.Logical.Traverse (FinishRun Won)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (SeekEntry Shared)
open Alias29.U2752.Signer.Scan (Lower)
open Alias29.U2752.Signer.Scan.Attached (lower)
open Alias29.U2752.Signer.Scan.Attached.Route (row Picked)

abbrev PaidCell (D : Finset Query) (p : Place) (l : Layer) :=
  Cell D (addr (index (layerNumber l)).val p)

def seenMap (D : Finset Query) (p : Place) (l : Layer)
    (h : Hash) (qs : List Query) (j : PaidCell D p l) : Option Ans :=
  if j.val.val ∈ qs then some (h j.val.val) else none

def showsOpp (l : Layer) (z : MachineState)
    (b : Opp (layerNumber l).val) : Prop :=
  ∀ (y : Place) (i : Fin (leaves (layerNumber l).val)),
    row y l = i.val → ∀ a, Picked y l a z →
      (b i).val = Lower.label (lower l) i.val a z

variable (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
  (c : Fin (newCT (layerNumber l).succ.val))

def startsPaid (h : Hash) (a : MachineState) : Prop :=
  let I := taggedInputs (layerNumber l) p t
  ∃ (x : SignerLog.Scan.TargetStages.Retry.A5.Paid)
      (d w u o v : MachineState) (y : ℕ) (bs : List Query),
    Launch x d w ∧ Entry x d w l y u o ∧ h = x.h ∧
    addr (rowIndex l).val x.p = addr (rowIndex l).val p ∧
    readTarget o = c.val ∧ TaggedLeaf x.h l o t ∧
    Builder x.h l o v bs ∧ Shared l I v ∧ SeekEntry l I o v a

def paidHit (r : PaidCell D p l → Option Ans)
    (b : Opp (layerNumber l).val) : Prop :=
  ∃ h a G qs z, startsPaid p l t c h a ∧
    FinishRun l (taggedInputs (layerNumber l) p t) h H₀ a (some G) qs z ∧
    (∀ q ∈ qs, ∃ j : PaidCell D p l, j.val.val = q) ∧
    r = seenMap D p l h qs ∧ showsOpp l z b

theorem paid_common (r s : PaidCell D p l → Option Ans)
    (b e : Opp (layerNumber l).val)
    (left : paidHit p l t c r b) (right : paidHit p l t c s e)
    (compat : ∀ j x y, r j = some x → s j = some y → x = y) :
    r = s ∧ b = e

theorem paid_separate (v : PaidCell D p l → Ans)
    (r : PaidCell D p l → Option Ans) (b : Opp (layerNumber l).val)
    (hit : paidHit p l t c r b) (matchR : Cylinders.matchesBlock r v) :
    ¬ paidVisit p l t c v
```

The startsPaid parameters p l t c must be explicit binders in that
order (use the section variables above). Bind D implicitly as in
R3uVisits. The output specification quantifies over all choices of
pairs, avoiding any choice of heap representation in the reader.

## 2. Preparing two physical starts

Take any witnesses from the body of paidVisit through TaggedLeaf,
including fullBlock when applicable, and omit the final inequality.
Use Entry.tagged_builder to get build, stored. Open build.cut.
R3uSource.tagged_source with the address equality gives Source l I v.
Adjoin tagged_bit for the third field of Shared. The tree identity
I.tree.toNat = treeNumber x.p l follows by substituting the first
Source equality, build.tree and Entry.physicalTree. Apply
build.setupSeek shared entry.counts, keeping the setup path and
price for §6. The returned a and ready give startsPaid. From **any**
startsPaid witness get Caller by ready.caller shared entry.req.pad,
AtSeek by ready.seek and OffersAt from Entry.callbackAllowed composed
with ready.frame. No equality between the two pre-builder states or
between their hashes is used.

For two starts, each address equality identifies the last coordinate
at ht2, the last two at ht1 and the last three at ht0 by constructor
injectivity. Hence the corresponding suffixes of the two places agree.
Construct CallSide between their o states. Apply BitVec.eq_of_toNat_eq
to the first two fields and use Entry.callbackDigit and
Entry.callbackUpper with reflexive Preserved. After cases on l,
digit and upperDigits at parentDigit depend only on those equal
suffixes. For the third field use readTarget and equality to c.val,
again by BitVec.eq_of_toNat_eq. The fourth is transitivity through
zero by req.pad. Rewrite both req.cursor for the fifth. Route.cursor
uses only top of the last coordinate, then additionally depth ht2
at ht1, then additionally depth ht1 at ht0, so the suffix suffices.
Apply CallSide.atSeek. The result is Side between a₁ and a₂.

For **any** comparison hash g apply together g as in
SignLogLowerReturnResult2752.lowerReturnsOfRecords with the first
start, shape_zero, rfl, links_zero, .empty, zeroArchive. Feed the
second start and Side to its final field. This gives FinishRun from
both a states under g with one shared tag and ordered list. There is
no claim that g produces either launch or either builder.

## 3. Comparing returns at one start

A stop is later than resultPC. Thus end_unique does not directly
apply at the return. Use the following intermediate statement with
I = taggedInputs (layerNumber l) p t, and open Issue, stop,
resultPC and the namespace of H₀.

```lean
theorem replayed_hit {h g : Hash} {a z z' : MachineState}
    {G tag qs rs}
    (start : startsPaid p l t c h a)
    (hit : FinishRun l (taggedInputs (layerNumber l) p t) h H₀ a
      (some G) qs z)
    (next : FinishRun l (taggedInputs (layerNumber l) p t) g H₀ a
      tag rs z')
    (agree : ∀ q ∈ qs, g q = h q) :
    z = z' ∧ qs = rs ∧ tag ≠ none
```

Extract both paths with lengths n and m. Apply Issue.replay to
the first prefix and trace, using agree. Work under g throughout.
For either successful return obtain the dry continuation exactly
as in SignLogUpperDivisor2752.won_bound. Compose ready.frame with
run.frame, move entry.req.toSaved by the resulting frame and
Won.base, transport the cursor at 0x1908, use Won.shared with
itself at x.p and Picked.inputs, then PathWindow.cut with hash g.
Only Won and the frame are needed from the original successful
run. In particular do not transport SelectedUpper to g.

If tag is none, apply extend_zero from R3uReturn to the second
prefix. The two completed prefixes from a reach different stop
PCs (successPC and missPC). Evaluate both by Prefix.finish at the
sum of their lengths. Their states agree, a contradiction by
cases on l. Otherwise both returns are successful.

Here is a direct proof of the needed no-return property of the
continuation. Keep the ordinary steps of PathWindow.cut_framed
in its construction. For positive offsets through the first
three steps of selected_both the PCs are callPC+8, callPC+16,
callPC+24. All differ from callPC+4 by cases on l. For the rest,
repeat the induction of PathWindow.before_reveal on the very
same Lower.to_reveal_framed steps. In the nonempty case its
reveal branch is impossible by remain and avoid. In the other
branch Direct.fetched and move give the next Inside, and each
current PC is in PathWindow.windows. None of 0x1c88, 0x1e10,
0x1f74 belongs to windows (finite reduction). The last PC is
successPC, also distinct. Thus each positive offset up to and
including the stop has a prefix to a state away from resultPC.
Formally retain, together with the prefix of length j, the
predicate

    ∀ d, 0 < d → d ≤ j → ∃ b, Prefix image g (stop l) z b d ∧
      b.pc ≠ resultPC l.

For the induction use the current to next ordinary prefix for
d = 1, and prepend it to the induction witness at d-1 otherwise.
The next state is either the last or the head of the nonempty
induction, where the preceding window argument excludes resultPC.
Equivalently carry the non-strict offset version starting at
pathPC and prepend the three dispatch instructions individually.

If n < m, complete the first path at n+j. Then m ≤ n+j by
evaluating the completed prefix with finish at m+(n+j) and the
second prefix with slack n+j. The latter step count is at least
m. At offset m-n the preceding predicate and transitivity yield
a prefix of length m ending away from resultPC. Two prefixes
of equal length have equal states by evaluation at slack zero
(observe_zero), contradicting the second return. Swap the paths
if m < n. Hence n = m, z = z' by the same zero-slack argument,
and qs = rs by applying both TracePrefix equations at zero and
calls_zero.

## 4. Recovering the full array

For a Won endpoint and each i choose a place with row i, filling
the other coordinates by zero. This exists by cases on l since
the dimensions in order ht2, ht1, ht0 are 512, 992, 512. Obtain
pairs by Won.shared with itself. Set b i to Lower.label at
those pairs. It fits in Fin (2^128) since HT3.value is the low
word plus the high word times 2^64 and both are below 2^64.
For any other Picked witness at that row the root pair agrees
by Picked.left and Picked.right (rewrite row in depth). Apply
Issue.Descent.same to the two trails, that root equality and
reflexive memory equalities. Descent.label proves showsOpp.

Two Won endpoints for one G with showsOpp have equal arrays.
At the same chosen place use Won.shared **between** them, giving
pairs and SameCells. The two trails, reflexive root equality,
cells.link, cells.lo and cells.hi give Issue.Descent directly.
Use Descent.label and both showsOpp equations, then Fin.ext
and funext. This proves equality before reduction modulo newCT.

## 5. Common and separate

Open both paidHit records. For q on both lists take a cell j
from the first list's coverage. Rewrite j.val.val = q in both
seenMap tests. Then compat gives equality of the two hash answers.
Use Issue.glue h₁ h₂ qs₁ for g. Its glue_left and glue_right
give agreement on the respective lists. Apply §2 with this g
and §3 on each start. Both lists equal the shared comparison
list and both endpoints equal the corresponding comparison
endpoints. Its tag is some G by §3. Apply §4 to those endpoints.
For r = s use funext and split the now identical membership
test, using the common hash equality in the positive case.
This gives paid_common, including when the lists contain repeats.

For paid_separate take the failed visit's hash as g. Produce its
seek by §2, placing the success first in the comparison. For
every query of the success choose its cell, use matchR on that
cell and rewrite by fullBlock. Thus §3 forces the common tag
to be some G. The second FinishRun now gives success on the
failed physical start, under its own hash. Use the actual setup
chosen in §2 and the budget argument below to contradict the
last field of paidVisit. This reasoning uses no trace equality
hypothesis on failed visits.

## 6. Actual successes are included

Use the following target, with opens for newCT, Bank, treeRun,
successPC and readTarget as in R3uVisits.

```lean
theorem paid_covers (hb : Bank.book ⊆ D)
    {x : SignerLog.Scan.TargetStages.Retry.A5.Paid}
    {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l)
    (v : PaidCell D p l → Ans) (all : fullBlock v x.h) :
    ∃ r b, paidHit p l t c r b ∧ Cylinders.matchesBlock r v ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h u l).1 =
          (b i).val % newCT (layerNumber l).val
```

Use §2 at the physical hash, keeping the strengthened list
information below. Prepend entry.pre, build.path, setup and
run.path. By SeekEntry.caller the setup and return lengths together
fit Offers.blocks + Offers.ordinary. By Retry.request_room the
builder, those two lengths and the path allowance
684 * Route.depth x.p l + 682 fit reportSteps. entry.pre includes
room for reportSteps and allowance l ≤ CYCLE_LIMIT by cases.
If the tag is none use extend_zero to finish at missPC (four
instructions fit the path allowance) and Prefix.finish to contradict
hit. For some G complete by PathWindow.cut as in §3. Its price
fits that same path allowance. TreePath.result identifies the
endpoint with the physical treeRun. This also proves the implication
from a successful FinishRun on the actual setup to successPC used
in §5, independently of hit.

For the coverage field strengthen the search proof as follows.
Track the conjunction q.1 = 0 and row2752 q = some (addr
(judgeIndex l) x.p) alongside permitted. The latter alone has a
vacuous implication when row2752 q = none. In SignLogPacketClass2752
retain the equation passed to permitted_of_some in top_permitted,
suffix_permitted, branch_permitted and offer_permitted. In
SignLogA5Packets2752.treePacket the first component is rfl and
the equation is precisely that retained conclusion in the three
cases. In phaseAllowed retain these facts on the first tip, extra
tip and matched pair. All other lists are empty. Thread this
conjunction through the append in taggedPrefix, taggedSearch,
SeekStop.allowed and commonSeek. For callbacks the first component
is again rfl. Entry.callbackAllowed's proof applies offer_permitted
using callbackDigit and callbackUpper, so retain its equation too.
Supply it at every Preserved state by frame composition. In together
carry the facts through the inactive branch unchanged, the singleton
append at a root using that strengthened callback premise, and the
recursive append using frame transitivity to pass the premise on.
The peer list is already equal. This strengthens only the seek and
callback trace, never the builder trace. In each layer rewrite the
address by same and reduce judgeIndex, rowIndex, index and both
address definitions by cases. Now ⟨⟨q,hb (Bank.included first)⟩,eq⟩
is the required cell, where first and eq are the two retained facts.

Choose b by §4 and r by seenMap. The matchesBlock proof follows
pointwise from all in the membership branch, with the other branch
impossible. Use showsOpp at the physical place and the Picked
witness used by PathWindow.cut. Apply path_target to its output.
By cases on l the divisors are respectively 55713, 55563 and
54398, exactly newCT at 2, 1 and 0. This proves the final equation.

## 7. Installing the fields

For each of the three concrete places of SeparateVisits build Paid
by setting successes t c to ⟨paidHit p l t c, paid_common p l t c⟩,
zero to paidVisit p l and separate to paid_separate p l. Specialize
by layer before constructing the record to reduce the dependent
block types and carry indices. Thus PaidVisits holds by identity
and SeparateVisits by the same separate proofs. For each actual
tagged hit apply Cylinders.select_of_success to §6 and then reduce
outCarry. There is no totality requirement on synthetic starts
and no transfer of this result to an arbitrary prechosen Calls.
