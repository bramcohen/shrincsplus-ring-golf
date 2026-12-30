# Local record recovery on the capped signer

Two different inductions are needed. The first compares two destination
tables before a marked launch. The second works at one accepted verifier
trace and identifies the two starting operands and, on a signed opening,
the bytes of a particular return. Neither follows just from equality
of Boolean verifier results. The assumptions here are the local trace,
first-read exclusions and physical placement specifications of
[UpperRecovery](ReaderUpperRecovery2752.md), including R1, R7 and S11
at the capped image. These are conditional reductions.

## Recovering the records needed for the marker

For a deterministic isolated execution fix its initial configuration,
including its incoming carry and cap. Retain a trace of internal steps
and oracle calls through **first** return, including failed searches.
The invariant after k steps is identical state and identical prefix of
the trace. An internal transition uses only the state. At a call the
common state gives the same address. It suffices that the two tables
agree on the address of this occurrence in the first trace. The next
states then agree, proving the invariant and the same first return by
induction. This is one-sided agreement on the visited set. For example
a program that reads 0 then reads its answer requires agreement at that
second address too. Agreement on just its successful output is inadequate.

At the two usable copies of [ProjectedMarkers §3](ReaderProjectedMarkers2752.md)
the deleted set consists of genuine quarter tops at the marked p.
Recover each upper search in dependency order on the destination
table. The installation fixed point gives the same replies at all
examined upper addresses, independent of a free completion at an
unexamined cell. More explicitly, installation gives the PRF starts,
and after each chain call its answer fixes the next address. Retain
the successful or failed upper return and all selected child references.
Thus the launch parameters supplied by those records agree. No upper
packet is a deleted quarter. This is replay of isolated upper searches,
not a claim that the whole signer bypasses p.

For q different from p the fixed fill uses only deep cells. Its two
row-two children therefore agree at each site. Invert the quarter
translation using those children. It is the same map on the two sides.
At every examined normalized address the mapped physical packet has
position q, so equality off the deletion set and the placement identity
give the same answer. The induction recovers the entire examined
record and its repeat tests. For an inactive failure retain its actual
failure prefix, for an inactive repeat retain the repetitions.
Unexamined active cells are immaterial. Hence only p's local leaf
decision can differ. This proof needs agreement on **all visited**
addresses, including unsuccessful attempts, and common entry parameters.
If a predecessor changes the incoming carry the induction cannot be
started from equality of local table restrictions alone.

## A reverse obligation for each column

Use Cuts as specified in [UpperRecovery](ReaderUpperRecovery2752.md).
Write N=p+9. A column c at known endpoint proves, by induction up to
j ≤ d(c), both same(c,j) and j ≤ D(c). At j+1 apply step to the
induction result at j. To identify a fed column i it suffices to run
this induction to the one witness j of its feed and project step's
last conjunct. Thus no list of recovered feeds is needed in Lean.

Induct on the distance N−i. The last three columns are given. At a
smaller i take the later c from cover. Then N−c < N−i, giving its
endpoint and hence the desired feed. Taking i=0 in cover is legal
even at p=0, and this single actual step gives opened. The inequalities
at all terminal depths sum to equality by mass. If any were strict,
Finset.sum_lt_sum would contradict mass. This proves Cuts.Done,
including cuts of length zero.

For the physical step use the first public occurrence of the indicated
unary packet. A free hit on the target projection gives the local
output mark. Prescription identifies the predecessor and its actual
operands by the indexed trace and no-repeat condition. The predecessor
index T[c]−1−j is strictly below the public endpoint. Availability of
this **index** gives an earlier active issue with
T[c]−D[c] ≤ T[c]−1−j, hence j < D[c]. Before opening one can choose
the submitted digits for D. The first forced issue then identifies
the actual common screened digits. The feed cover is supplied by
the checked draw schedule: for i<p use slot i/2, otherwise
ceil(p/2)+(i−p)/2. The first two delayed slots require offset ≥4
and the last offset ≥6. Thus the feeding column really is later.
These are the local schedule and release inputs, not injectivity of
hash outputs on arbitrary inputs.

## Selecting the draw and the starting pair

At each height l the climbing trace starts from the recovered root of
height l+1. Invert the selected ordered joins in verifier order, keeping
the other child. Order comes from the direction bit even on equal
operands. The local exclusion at each free call and uniqueness among
examined entries identify the selected children. At linked calls,
if the first were free the backward exclusion makes the whole list
free, and the time-order and terminal exclusions contradict that case.
Otherwise propagate prescription forward. This supplies the last
three endpoints used above. Readback of the now common digits and
the recovered sibling remainder give the draw rank and carry. The
submitted packet therefore passes the actual strict acceptance test.

For l=3,2,1 use the upper history. At l=0 first use opened at this
exact leaf to establish activity. The relevant offer belongs to the
recorded owner family R. Indeed [upperOffer](../../src/Uniform2752ReaderPhysicalUpper.lean)
requires positive layer even when the leaf index is zero. At the
actual first read a free passing owner offer would give the judge mark.
The remaining case is a prescribed draw of this active owner. The
recorded word is the table word by placement. In the isolated successful
history write the list of offers as rejected prefix followed by the
winner. A member with passing word cannot be in the prefix, so equals
the winner. This argument identifies the **packet**, not just the
rank. For example two packets with the same passing answer on different
searches would not be distinguished by answer equality alone.

Apply this descent at 3,2,1,0, keeping the field evidence at each
step. At zero pass the winning ordered pair to the owner's saved tree.
Walk through the selected recorded joins, recovering each opposite
operand. The final root packet identifies both half zeros by uniqueness
of its encoding. The direction bit places one at (path k τ).site 1
and one at Sibling (path k τ) 0, exactly Event.Steps.start.
There is no assertion of a prior issue through the entire verifier
path. A prior opening of a leaf may have used another lower leaf.

## Binding on the signed branch

Fix the actual same-message, same-salt return at the common digest
profile and a Tail of its reached capped callback. The physical writer
specification identifies the selected data at this tail. Compare top,
four leaf and 36 path operands **before** division. On each path edge
the verified Good and common recovered opposite give the same quotient.
At a leaf the screen gives the carry bound and the common combined
word gives the quotient by newCT. At the top use the bounded common
candidate before dividing by 2^19, 5 and 75723. These are exactly
[Common.fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ca17b7942/src/ReaderCommonOperands2752.lean).
Keep the 86 cut literals at offsets 0,21,43,64. The first 85 give
marks 46 through 130, the last gives lastTip. Each selected leaf
gives its nonce. The lower walk keeps actual operand equality at every
site. The mate at its cut gives that row's mark, even for zero steps.
The active row-one pair header identifies the nonce. The terminal
operand gives the full guard. This is the evidence required by
[Literals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a4d194b46/src/ReaderWriterFields2752.lean),
with upper recovery independent of the lower endpoint proofs.

For a standalone main-branch statement let w and v be the two
Wire.Sig2752 values at this profile. The literal equalities above
give equality of fields by splitting Fin 131 at 46, using function
extensionality on the arrays and the common quotients. Apply pack_toNat
on both sides and BitVec.eq_of_toNat_eq. This proves signed binding
to that particular return. On an unsigned branch stop at start. Even
identical start labels do not imply signed equality: changing just
the salt of an arbitrary field record preserves those two given
labels as abstract hypotheses and changes field zero.

## Lean decomposition

Use the Cuts and Done types of UpperRecovery. For deterministic replay
take next : (Q → W) → S → S and reads : S → Q → Prop, with next
congruent on reads at that state. At each k < n require equality on
reads of the first trajectory at k. Conclude equality at every k ≤ n.
For draw selection use q ∈ rejected ++ [winner], every rejected member
fails, and passes q. The upper induction takes climb and a history
at each recovered level. Separate the positive-level membership proof
from the zero-level proof requiring activity, then use the winner
lemma and the retained continuation to descend. Bind to pack only
after obtaining the lower endpoints. In particular the local reads,
trace membership, quotient and writer premises are not discharged
merely by this induction.

[LocalRecordCuts2752](../../src/LocalRecordCuts2752.lean) implements replay, column recovery and identification of a passing recorded packet.

[LocalRecordStart2752](../../src/LocalRecordStart2752.lean) separates the positive-layer and active-owner membership premises.

[LocalRecordBinding2752](../../src/LocalRecordBinding2752.lean) derives packed equality from Steps, the literal implications and a common pre-division record for the 41 quotients.

## Eliminating the saved-tree premise

Index the owner path from its accepted offer at depth zero through
the last recorded join at depth n. At depth i let a(i) and b(i) be
the verifier and selected ordered label pairs. Keep their own place
and channel. The local premise at i<n is the recorded-child rule:
if the two path operands agree at i, the two packets at i+1 agree.
To see the rule, the path operand is the target output of that child
at its specified index. On a free first read this triggers the local
output mark. On a recorded read, absence of repeats among examined
outputs at this index identifies the saved entry, hence the packet.
Use the same rule for the final owner root. These rules are local to
the active trace and do not require global injectivity of the hash.

Start from equality of the offer packets, supplied by the recorded
winner lemma. By induction at i use upper_unique to recover *both*
operands of the current packet. Select the next operand by the
direction bit and keep the opposite equality for this edge. The
recorded-child rule then gives the next packet equality. At n invoke
the final rule and Root.unique, obtaining the two half labels. Define
the identification at each child site of row zero by equality of its
corresponding reconstructed and selected labels. Applying the two
identifications to dir 0 and its complement gives StartAt by
Path.follows and Sibling. This derives the saved-tree premise of
Recovery.start and yields the ordered sibling equality at every
depth, even if the operand values are equal. The finite induction
also covers n=0 without presuming an intervening join.

[LocalRecordOwner2752](../../src/LocalRecordOwner2752.lean) derives both labels and all ordered siblings from local packet steps.
