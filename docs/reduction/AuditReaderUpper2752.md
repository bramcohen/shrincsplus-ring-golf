# Audit of the upper comparison interfaces

I checked the following parts of ReaderUpperAcross at 6abafc73e,
NonceUpperAcross at 0e643e357 and NonceFullPass at b037832bd.
This audit assumes the separate builder comparison and its seed
and tree premises. It does not audit the inner ViaMarks induction.

## The lower-layer comparison

The cross-key hash change in eligibleResult is sound at the stated
boundary. Entry.commonBuild takes an explicit hash. Apply it twice
with the respective hashes. Its models have one common list per
payment, and each has its own ModelFields, CallSide and Shared.
Shared in SignLogA5Triples only compares the tree and the active
rectangle f < leaves l, k < 9. Its remaining conjunct bounds bits
of the logical input at k in [2,5,8], so take that conjunct from
the left. This validates replacing J by I in the two right models.
For setupSeek keep both right counts and each right prefix.

The five equalities of Side in SignLogHeapOfferSync compose by
transitivity, including the shifted parent value. In ModelBuild.run
keep the original right CallSide for the cursor rewrite. Use the
composed Side only for the argument to models in Together. Its
suffix has the left hash. PublicAt on that list licenses exactly
the orientation y.h q = x.h q required by Issue.replay. The
resulting prefix and trace concatenate after the empty setup
trace. The bound is 5523 + 721000000 + 7000 = 721012523. No
builder trace changes hash. ModelRun.selected uses result only
through Won. Do not construct the stronger right FinishAt at
the new hash. Payment.selectedAcross has independent list binders
for the two payments and a single chosen pair parameter, exactly
as supplied by Won.shared.

The list guard follows in the nontrivial cases as claimed.
SignLogA5Packets.treePacket gives byte zero and kind 1, 9 or 2.
Even the two exceptional tag-zero branches in classifyWords are
not wotsChain. The only wotsChain branch requires kind zero.
Entry.callbackAllowed gives 4 + 256·digit + 4096·index at word
zero, so DirectGate.offer applies. Each lower permission excludes
every leaf row. In Traverse.together strengthen the list predicate
on the witness obtained from the physical left traversal, before
eliminating the existential. The same rs parameter occurs for
every model of that witness. A separate existential for a second
guarded traversal would require a uniqueness argument.

## Top pair and target

The fullPass hypothesis is the pair of Trees, including child
choices. Comparing only their values would not identify the saved
path. For the leaf stage the scheduled equations suffice on the
reference list by firstTree. For the scan stage use scan_common
for row none and the circuit tag and kind tests for Direct,
including recovery. Hence fullPassAcross supplies exactly the
equality needed by targetAcross once answer_root supplies one
successful pair.

For atPick the two Wf cases give respectively [412,824) and
[2,412). Indexed on a join provides both child indices for each
entry in es. pick and pickH both use the selected index itself
as the tip nonce. This agrees with the first component of tipLR.
At fuel zero in atPickH the room hypothesis indeed forces a tip.
At a join, (2·j+b)·2^f ≥ j·2^(f+1) and the highest child of 411
is 823. Thus recursive use is justified even on the last row.
In the first pass retain the post-fill HalfIndexed witness when
splitting the outcome. In recovery use the indices in es supplied
by Kid.idx after selecting the use entries. These indices cannot
in general be replaced by the positions in the use list.

For selectedTop, the constructors of LivePath supply exactly the
nonstop tests for returnedPC. The second prefix of dualTrace on
pricedReturn therefore has the same stop predicate and initial
state. Both endpoints have PC 0x1010. Comparing finish at the sum
of the two lengths identifies the lengths, giving the required
bound. Returned.boot returns a BootFrame at the state computed by
bothRun for this very payment, independent of the existential
tree witness. Its path gives saved words through this common state.
This avoids comparing states at unrelated stop predicates.

The recursion in SaveTop.source uses parent i/2 and selector i%2.
Thus the pair roots at 2,3 suffice for every i through 823. For
i ≥ 412, atTree identifies only the low 32 bits of the third word
across payments. This suffices because HT3.nonceValue extracts
exactly half zero before zero extension. Within one payment the
Saved.leaf equation transports the full third word to its copy.
For the target, equality at the sibling of depth zero needs only
the two 64-bit value words. The carry target is that label modulo
55304 and hence agrees. I find no extra equality-of-secret premise
in this step.

These checks support the conditional paper comparisons. They do
not provide a Lean validation or certify the external tree builder,
record law or the mixed owner comparison.
