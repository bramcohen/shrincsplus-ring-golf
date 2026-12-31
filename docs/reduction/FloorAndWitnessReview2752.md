# Capped call floor and verifier handoff audit

Paper review of SignLogCapFloor2752 at `dfd1cb183d`,
SignLogSelectedWitness2752 at `76fa85d95` and ReaderVerifierRelease2752
at `4cd5b9e40e`. I checked the execution interfaces against the lower
return sources at `00eb9ae4b`, CapIssue at `63a354e81` and the issue log
at `23348c9ae1`. These are conditional arguments. None supplies the
physical traces from an arbitrary winning execution by itself.

## F

The proposed successful_sign_calls_of_boot has the right quantifiers.
CapIssue.Boot with top constantly True still quantifies over every
hash, message and secret key. A generated public key premise in
CapIssue.Statement would leave a gap here. Boot's first disjunct reaches
the zero return and then miss, incompatible with success. In the other
disjunct use stopped at CYCLE_LIMIT and the Ready witness for that very
evaluation. There is no inference of startup from a later successful
verification.

The following slightly stronger induction makes the scan credit explicit.
For any fixed live ScanAt and arbitrary successful remaining fuel f,

    2838649 ≤ calls h (Riscv.execute SignerLog.image f s).

Split the prefix into LogCap.call d's prep, its atHash at the actual
answer and dispatch d. They contribute 0, 1, 0 to the lower bound.
Keep that one even if all subsequent reentry credit is discarded.
The peeling operation is valid because an unfinished prefix of length
k and a successful execution of length f force k ≤ f by stability.
Splitting at k preserves the suffix exit and adds the raw call counts.
For rejected branches use Arrived.continueWith with impossible post
and Arrived.halt_post at the successful terminal state. In each live
successor the measure 2^25−i decreases. In the payment case split on
Reaches from the post-dispatch state, as in the paper. A positive
cut need not be first. Its unfinished witness suffices for peeling,
and the live arm increases i. In the negative branch every lower zero
return would give that same reachability witness by composing from
the post-dispatch state. Maintain Arrived as well as Span for this
argument. Thus all three builds and the descent to pc 218 occur on
one run before the successful exit.

The physicalFinish projection checks out. Use commonSeek with L₀,
books_true, trivial, shape, one and links. SeekStop.realize needs no
tree-number premise. The use of treeNumber in together is for
charge.allowed. Drop that field. For each hit apply pairedTurn to
two copies of the same physical callback and take .2.1. Retain
charge.cost and charge.links. In the more branch use first.smaller
at the repeated seek and first.append after recursion. No assumption
on the model run enters this projection. Tables and HasCounts both
reduce to allCounts on Bitmap.mem. Pass req.pad to SeekEntry.caller
after Shared and take .1. For a win use Won.shared with itself for
Picked and the preserved cursor for the other field of Report.
RecordBounds is only needed in the stronger alignment conclusion.

For startup the interval of 31165283 instructions at 0x5e04 is
separate from the eight entry instructions. Counted.treeSeg .sign
provides calls, while the unfinished result needs the independent tree
execution. HT3Builder.within gives HT3Clear.Inside below that length.
For the induction from j to j+1, split both executions at j, use
prefix_eq for the common state and fetch_eq there for the one-step
count. No fetch at j = 31165283 is needed. A shorter arrival at
0x1238 would be in the eight entry PCs or the disjoint Inside interval.
Consequently startup alone pays 380723. The same argument at the
full initial fuel, without using an arrival or success, also supplies
the unconditional one-call sign premise used in replay estimates.

The three build terms are 570411, 917683, 570411. Their sum 2058505
plus 780143 gives 2838648. With startup this is 3219371, margin 2184
over 3217187. Keeping the scan call as above gives 3219372, explaining
the extra unit in ReaderR9Proof2752. The proposed weaker statement
suffices. Carry Span through the actual seed, pair and link HASH
constructors in the row induction. Charge or FixedSegment alone gives
no lower bound. This is fresh transcription work in addition to Boot.

## S11b

The head and tail must be recovered before the existential in Typed.
In SignLogOwnerStored2752 use the same back, done.path_span,
ownerNode_callback and common as SavedSlots.typed. Retain the specific
path in the application of Head.join. In particular take the observed
pairs at the pre-callback state and evaluate pathField at the returned
state. TypedSig itself hides l, r, n and the pairs. One cannot project
the path equations for prescribed pairs from that existential alone.

For the salt take the physical half of Front.choicePair or prove its
physical projection when there is no model. In SignLogA5Typed2752
menuBounds.opening consumes nextBank .ht0 at the current state. This
needs the preserved physical bank through the actual seek and resumes.
Once ok is available, physical_salt in SignLogOwnerSaltFixed2752 takes
just the two pre-callback words and ok. Apply salt_triple there. At
return, headD 0 on the joined fields and field_zero give the same
natural value. For 64-bit words L,H,P the expression
L + 2^64 H + 2^128 P below 2^92 forces P = 0 by nonnegativity,
L by reduction modulo 2^64 and H by quotient. This proves all three
returned words without transporting a pad assumption through the
callback. This argument still needs the two initial words at the hit.

The four verifier cuts are sufficient. A convenient intermediate lemma
for each i : Fin 3 and continuation f : Pair → Option PublicKey is

    lower h a w i f (P i.castSucc) = f (P i.succ).

Unfold lower and dispatch, rewrite pass at i.castSucc, reduce the some
branch, unfold path and rewrite edge, reducing the bind. Apply three
times after replacing LoadedPath.labels by P 0. The last dispatch uses
pass at 3 then root. With d = ⟨a,w,reply'⟩, obtain reply' by rewriting
the salt using TypedSig.salt. VerifierTyped2752.Decoded.result gives
the output by .1.mpr. Use this same output and those three words in
SignLogCapIssueSelected2752.selected_result. This is a direct proof
of selected_cuts. The converse, recovering a selected physical trace
from verifier success, is not used.

The producer condition is substantial. Keep the link witness at
creation, bind the prior path words to the actual writer and carry
the selected child and opposite record through each handoff. In the
ordinary nondividing case write t = Bq+r and r = Mj+c. A code
131j+q recovers both digits only with q < 131 and the matched residue
c. Keep t < 131B and 0 ≤ c < M at that turn. At the last turn the
two low residues and the key residue determine the missing digit
modulo 5 only with the actual top equation. The cut proof establishes
no such provenance on its own.

## R9b

release_pair exactly matches the two arguments of gridBounds_of_gates_pop
in ReaderPopulation2752, with the weight constantly one, InactiveVerify
and InputEv false, UpperFail = I ∨ L and OutputHit = η. For signal,
split on Fail first. Rewriting xs to [] contradicts event_nil. Then
split on E and in the negative branch use localRun.2 after applying
all six premises. For so take the first projection under those same
premises. Define xs and y before introducing either goal, using the
same choices at each ω,a,s, including the fallback when Keep fails.
No change to the sign program is justified by verifier agreement.

steps_of_tables is valid directly by the constructor of Event.Steps
in Uniform2752DescentAssembly. Use A, B, constant True and lastB.
Each of mateStep, actStep, pairStep pairs trivial with the supplied
membership at the requested indices. Both start fields are trivial.
This does not manufacture Mem. The proof of those three tables must
still identify inputs at the earlier uncached histories and transport
availability to the terminal helper list. Equality of two digest
outputs alone cannot identify their examined inputs. Use the distinct
examined outputs and retained choice pointer hypotheses separately
from uniqueness of a match. Likewise the verifier output equation
does not imply read membership. Strengthen each passing segment with
the queryList equation in the paper while constructing it.

For the release retain the following two implications at the installed
point, with c = replayCore (config g) r T es emptyCore.

    event P c.sd y → g.covered c.sd y
    Stopped.signal g c → η ω.val a s

These are installation obligations when g and η are parameters.
ReaderIssueLog2752.issueLog_signal_of_history consumes the first result
alongside a read, T equality and the unsigned condition, and yields the
antecedent of the second. A read alone cannot prove T equality.
replayCore_signed_empty exposes an optional issue response and chosen.
Use pad erasure, reverse membership, hiss and hans on the same entry.
To replace none by some one needs success for that occurrence from
the installed win or active signing postcondition. Given the selected
writer, first-present agreement fixes the salt. Transport the digest
before identifying profiles, prove BoundTo for this one decoded forgery
and apply binding and novelty. No universal binding over alternative
accepted byte strings is required.

Thus the two small interfaces and the final invocation are suitable for
transcription now. The physical producer, passing verifier query traces,
installed first-read and availability laws, and same-writer field
identification remain hypotheses or separate proof work. The three
notes do not yet constitute a closed reader.
