# Composing the signer walk with the leaf frame

Use the two-entry proof of SignLogHT3HeapReturn2752 and the operational
conversion in SignLogHT3SliceEntry2752. There are two different memory
frames here. The walk starts at first seek s. Its Kept invariant may
be taken relative to s itself, since CallerFrame s s is reflexive.
More generally let V be the state on which the walk's CallerFrame is
based. The earlier leaf calculation from entry E through V supplies

    V[q] = E[q] for q < 0x2000 or 0x6210 ≤ q < 0x80000 or q ≥ 0xff6000.

This is the range of LeafAll.call_caller. The four instructions from
entry to treeState do not change memory. If the frame installation
is included before V, its preservation on these addresses is required
as well. The proof below uses no information in [0x2060,0x6210).

On closing the walk obtain Exit V t o. Its caller equation covers
the entire displayed set, since 0x2060 ≤ 0x6210. Compose pointwise
to obtain the same equation between E and t. The eight individual
startup words, 16 and 24 lie below 0x2000. Both bitmap intervals,
count workspace, LOG and [0x70010,0x710e0) lie in the middle interval.
High startup words are in the last interval. Thus this one equation
supplies Chosen.frame, log preservation, both seed words and BootSpan.
Use the loader zero at LOG.

Let A be fullPass of the triples returned by leaves under h. Applying
evaluation to the definition of root gives Option.map scanFull.pair
of the evaluated A. On a successful value p obtain a with evaluated
A = some a and scanFull.pair a = p by cases on that option. Exit.hit
then supplies x10 nonzero, the equality TopCall.pair t = narrow p
and all Source bounds. Widen both components and apply root_narrow.
This identifies chosenPair t exactly, and hence the mark for Chosen.
Together with the preceding paragraph this gives TopBack E t (mark p) t.

For calls, expand the same bind under h, discard the pure final map,
and use the concatenation of the leaf path with the walk path. Apply
top_priced with the independent whole-run price. Package the identical
n, the two prefixes, BootSpan, hit, pair and TopBack for the boot
wrapper. Its frame argument needs only BootSpan.

For Lean keep the frame equation generic in E,V,t. Split the eight
startup words once and use interval inequalities elsewhere. Prove
the evaluation and call equalities separately with symbolic sk,h.
Keep A opaque in the option split, and apply walk through its exported
statement. The new join_batch theorem in Top2752ScanJoinBatch already
retains COMPLETE through filtering. Instantiate it with the parent
and two child projections and attach batch_indices by SimRun.inv.
There is no need to elaborate another version of the completion loops.
