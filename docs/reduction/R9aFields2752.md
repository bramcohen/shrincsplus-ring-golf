# R9a field assembly on one retained visit

Base 0bc29f3e1, with SignLogRetainedHead2752 at 1ab5c7da2 and the
Offered statement at 0e6085813. This is a local physical reconstruction.
There is a separate service identification obligation below.

## Quantifiers and boundary

Fix the successful paid command, with all the arguments to
`Front.keptHead`. Eliminate its existential **once** to get r and h.
Use r.offer, its state s, returned state i and profile k = profileIndex r.a.
Use the actual salt σ = CapIssue.salt x.entry x.h x.n. Write U for
the owner tip computed from x.rowIndex, observed k x.rowIndex s and s,
and A for x.h (query s). Write B j for (PackValue.triple s.mem j).toNat.

For a numeric array V : ℕ → ℕ define
`render k V o` by testing OwnerFinish.Ranges V. On success hV return
some (Wire.pack (hV.head.attach (o.fields k))), otherwise none.
Here o : Selected.Opp is a vector of bounded sibling values. Values of
V outside [0,144) are immaterial. The local target, for the array below, is

```lean
∀ path, Tail k x.rowIndex (observed k x.rowIndex s) i path →
  ∃ v : Wire.Sig2752 k, render k V r.o = some (Wire.pack v) ∧
    VerifierRelease.Fields v (r.offer.ok.head.attach path)
```

The same v works before quantifying over path. The array uses no Tail,
packed answer or winning output. It does use physical source reads.
To substitute the actual panel call, one must show its payload on the
recorded history, message, merged view and lookup computes this render.
PanelData.sign alone cannot imply this. Panel.payload can be constantly
none with a matching constantly-none sign function. At any retained offer,
Selected.witness supplies a Tail and none cannot equal some (pack v).
This is an obstruction to the unconditional local implication, without
asserting existence of a global trial meeting additional service laws.

## Constructing the numeric array

Use the following disjoint writes, with the default B. Each equation
is with OwnerFinish.input x.rowIndex (observed k x.rowIndex s) s A,
called I. In particular no hypothesis of equality with a typed mark is needed.

* At 0 put σ.val. Project the salt equation of Selected.witness r.offer.
  By Ranges.head its left side is I 0. At 1 retain B 1.
* At 2 and 3 put the bytes of the records at the half sibling of U.x17
  and quarter sibling of half U, respectively, in U. In expected the
  winning interval misses both, and replacement takes its first and
  second branches. At 4 through 47 retain B. Thus for mark j < 46,
  j = 0, 1 select those two records and j = 2 through 45 select B (2+j).
  These are the physical bank reads. Identifying B with a separately
  simulated bank still requires that bank's read invariant.
* At 48+j for j < 21 use the bytes of lowerValue U (winningMark A j).
  This is input_winning. The index d satisfies d + decoded A j = 53
  by winningMark_bank. Do not read a stale pre-callback triple here.
  At 69+j for j < 22, 91+j for j < 21 and 112+j for j < 22 use
  the saved triple B at that index. All miss expected and replacement.
  These intervals abut since 48+21=69, 69+22=91, 91+21=112, 112+22=134.
  Their union with the first interval is [48,134). At 133 use lastTip
  (120 low bits, radix 262). The other 85 indices are exactly 2+j
  with 46 ≤ j < 131. No identification of the last tip with a mark
  having a different split is needed.
* At 134+l use (HeadTrail.nonces r.pr l).toNat by h.nonce. At 138
  use the 32-bit word at quarter U + 48. Ranges.nonce_zero follows
  from I 138 < 5 by decomposing the two shifts by 64. Thus input_nonce
  applies even without a zero-pad premise. At 139 use Top.quotient
  x.across by r.quotient with the original Front, Launch, Held and
  RootWordsAt x.roots x.old. At 140+l use HeadTrail.labels r.pr l
  divided by newCT l.val by h.quotient. In all these projections
  r.wire reduces to the same head attached to r.o.fields k.

For the default cases, unfold expected and replacement. After excluding
2, 3, [48,69) and 138 both return none, so getD returns the triple.
The enumeration proves V j = I j for every j < 144. Transport each of
the eight Ranges bounds along this equation, including 133 separately.
Project head.attach, use the equation at each index and the path result
below to construct Fields. This also proves the successful branch of
render, with no range premise imposed on the service output.

## The descending cursor

Set a = k.val % 2 and b = k.val / 2. SignPathCursor.top_count identifies
the physical HT3 count with topCount k = 7-b after omitting the special
top sibling. lower_count identifies the next counts with 8,9-a,8.
owner_height identifies the last height with OwnerPath.height (owner k).
For k = 0,1,2,3 this is respectively 4,5,5,6 by owner and height,
hence 4+a+b. The special leaf siblings are already in 140 through 143.

After n ordinary writes the cursor is 180-n and the initialized suffix
is [180-n,180). Initially empty, it is preserved by a special write.
An ordinary write puts its value at 179-n, strictly below every earlier
position and at least 144 since n < 36. Thus it extends the suffix
by exactly one and leaves prior slots untouched. The consecutive cursor
endpoints are 180, 173+b, 165+b, 156+a+b, 148+a+b, 144.
The corresponding path index is 35-n, not n. The four possible counts
sum to 36 in every profile (five blocks per profile).

The source version of this induction is already available in
SignLogActualSiblings2752 and SignLogSelectedSources2752. For each
j, tail_sources supplies an Earlier.Source and identifies the path cell
with Wire.pathField k j of that source. r.source identifies its value
with r.o.val j on the same prior, after r.idx. Proof irrelevance removes
the bound proof. This is exactly r.unique, so rewrite any supplied Tail
to r.o.fields k. No existential choice of a second history is valid here.

## Remaining integration

A service-side replay must obtain the selected records, saved triples,
nonce, winning marks, roots and siblings from its allowed observations.
The theorem does not establish measurability or grant availability by
letting the panel inspect private machine state. Nor does it provide
Arrived, the plan, or failed-index exclusions in Prepared.

ReaderFieldsRender2752 gives the five cursor equations and numeric
range transfer. The path argument is the common Opp vector.

ReaderFieldsSources2752 proves collect_eq by distinguishing the two
records, winning range, nonce ranges and saved triples.

## Binding the returned buffer

For a terminal state T define returned T = some (readOutput sub.sizes
sub.layout .sign T). Suppose T and the selected post-callback state i
are both Arrived from the same entry with the same hash and T is halted.
ReaderWriterReceipt2752.from_offer yields a path p with Tail and the
equality of the read buffer to pack (r.offer.ok.head.attach p).
Rewrite p by r.unique. By numeric applied to collect_eq obtain v with
render = some (pack v) and Fields v r.wire. Apply same_bytes to the
latter and compose the two byte equalities. This proves render =
returned T, with no assumption on payload. For every other Tail q,
r.unique q rewrites q to the same vector. This proves the requested
existential for returned T and, by substitution, for any call reducing
to render. The substitution requires a rule for that call.

Even without Retained the buffer version holds for every Offer. Two
Tails agree pointwise by transitivity through the same pathField and
Fin.ext. By function extensionality they are equal. Therefore from_offer
gives the byte equality for every Tail, and the attached signature itself
witnesses Fields by reflexivity. This isolates the exact service obligation
in Trial.Offered. Replace its inner conclusion by the equality of the
actual panel call with returned T (keeping the same arrival and offer).
In one direction use this buffer argument. In reverse choose the path
from from_offer, specialize the original conclusion there, and apply
same_bytes. This equivalence only applies at retained offers. Defining
the panel globally by arbitrary private final states would require a
proof of independence of the chosen run at equal panel arguments.

ReaderFieldsBuffer2752 proves all_paths and fields_iff for any arrived offer.

ReaderFieldsRetained2752 gives KeptHead.assemble (one reconstructed
vector before the universal Tail) and KeptHead.buffer (the render
equals the issued bytes). The physical arguments are explicit.

ReaderFieldsOffered2752 specializes fields_iff at the exact annotated
history and merged view. Existential elimination separates the arrived
Offer from the retained buffer equality, which is independent of the
witness. Function extensionality and propositional extensionality then
substitute this equivalent predicate into Payments.

## A panel from a fixed family of retained calls

Fix the exterior first. Index by a type J *all* supported retained calls
over all compatible completions, including all relevant tapes and starts.
An index j supplies a public argument c j (annotated history, message,
view, lookup) and a terminal T j. Write B j for returned (T j).
A panel agreeing on the family exists iff

    ∀ j k, c j = c k → B j = B k.

Necessity follows by applying its payload to equal arguments. For
sufficiency, at argument u test ∃ j, c j = u. Return none on failure.
On success choose such a j and return B j. When u = c k the test
succeeds, and the displayed implication gives B k regardless of choice.
Update just payload in a base Panel. This is a single function on the
public arguments, fixed before specializing schemaAt. In particular
there is no selection of a new panel after seeing a tape. A table for
only one completion would give no such conclusion.

A sufficient local test avoids comparing final states. Supply each j
with a profile, Reads and Opp as in KeptHead.buffer. For equal c require
equal profiles, equal Opp values pointwise, and equal Reads at salt,
left, right, winning bank, four nonces, ring, root, four leaves, plus
equal saved triples **only** at 1, [4,48), [69,91), [91,112), [112,134).
For n < 144 split Reads.array at its guards. Every explicit branch
uses a listed component. The complement is exactly those five saved
ranges, by linear arithmetic. Hence the two numeric arrays coincide
below 144. Opp equality follows by function extensionality and proof
irrelevance. To compare render, use numeric with the second ranges
proof and first array, then same_bytes. The ranges proof on a retained
call is obtained by collect_eq and r.offer.ok. Alternatively use the
existence of a successful render from KeptHead.assemble to rule out the
failed test. Rewriting both renders by KeptHead.buffer proves the
displayed implication. This test suffices even if the unused buffer,
stale HT0, nonce pads and all unselected bank cells differ.

The test is sufficient only. No injectivity of the quotient map from
raw siblings is asserted. Proving the test on the entire installed
family still requires the selected-record and grant identification
from ReaderServiceRule §1. The construction makes no assertion about
arbitrary unsupported successes, and must use the full family if the
result is to be a single service for the experiment.

ReaderFieldsPanel2752 constructs the panel by changing only payload.
CallArgs.installed, unsupported and exists_iff specify its domain and
the exact compatibility test.

ReaderFieldsAgreement2752 restricts comparison to the savedSlot
intervals and the selected values. install_of_reads takes the
per-visit buffer result and a comparison on equal public arguments.

ReaderFieldsInstalled2752 substitutes the installed panel and the
current public argument into install_of_reads. Applying offered_iff
to that equality and the arrived witness yields Trial.Offered. The
family and its agreement proof remain explicit parameters.

## Determinism on the signer and its precise scope

For fixed sk and h take **all** arguments u, with any history, view or
ticket. Let S(u) consist of the successful states reached from
tailEntry sk u.m by Arrived under h. If nonempty choose a member and
read its returned buffer. Otherwise use none. This changes only payload.
It is well defined without completeness or a fuel premise. For T and U
in S, append the reflexive postcondition at U to the second arrival by
Arrived.continueWith. Apply Arrived.halt_post to the first arrival,
using the success of U. The result is T = U. In particular u.m = v.m
alone suffices for equal outputs. Substitution in offered_iff discharges
the panel equation for every arrived Offer in any such trial, including
every retained choice of the saved slots. No trace or range hypotheses
are needed here. This fixes the output even if two descriptions of a
visit used different witnesses for the saved reads.

A second statement handles different full oracles. For the actual
bounded signer program programs .sign (sk,m), let L be the list of
queries made under h. If g agrees with h on L, covered proves equality
of the return values. For successful runs from_result gives the read
buffers, unique by the preceding paragraph. The weaker sufficient
premise of agreement on the intersection of the two executed query
lists also works. Induct on the oracle program. In the query case the
initial request is in both lists. Its answer agrees, hence the two
continuations are the same program. Any query in the intersection of
their lists lies in the original intersection. Apply induction. This
compares bounded executions without requiring agreement elsewhere.

There is an important scope distinction. A fixed secret key is not a
fixed hash oracle. ReaderPreparation §1 explicitly leaves physical
message and salt coordinates to be filled later. A function chosen
separately at each h need not be a legitimate fixed preparation.
Intersection agreement is also not automatic when even the initial
salt reply varies. For example two salt sequences starting at 0 and 1
can reach the same salt 1 at their second and first candidates. This
shows only why the intersection proof cannot be applied from equality
of the ticket. It does not exhibit different returned bytes. The
remaining case needs invariance to the skipped prefix or a narrower
set of supported calls established by the physical preparation.

ReaderFieldsDeterminism2752 provides the fixed-oracle panel for all
calls and common_queries for two oracle computations.

## Comparing saved triples without comparing scratch memory

Consider Front x d w y u z a b and Held a b s t at the callback.
The relevant guard and deep marks equal the triples of **b**, the
isolated first seek. Indeed f.pair.fixed holds between a and b.
Transport by FixedHead.move with Held.left and the identity on b.
Consequently every one of the 45 low saved slots is independent of
all steps between first seek and callback, on the physical side.
There is no need for equal callback counters.

For 69 through 133 unpack f.trail at z. Move that same HeadTrail
first to a by f.pair.first.storage, then to s by Held.left. At
layer l and j < count l use triple_mark to read the revealed record
from the first state of that layer. These states do not change under
Prior.move. Dispatch n < 91 to ht0 with j=n-69, n < 112 to ht1 with
j=n-91, and the rest to ht2 with j=n-112. This yields all 65 saved
upper triples from the three selected reveal sources. The layer name
here is the child handoff, one below the wire layer.

To compare the isolated results one can avoid requiring equal step
counts. Take two Prefix and TracePrefix executions from the same
isolated start up to typed returns of the same profile. Require hash
agreement only on their common queries. Replay both under Issue.glue.
By evaluating the prefix at zero and using CapIssue.stopped each
endpoint is Arrived under that hash. TypedSig.halt works with *any*
hash, so continue both endpoints under the glued hash to successful
halts. Arrived.halt_post identifies the halts. The two stored output
equations now equate their packed signatures. Wire.pack_injective
gives equality of the typed signatures. This covers even differing
numbers of rejected callbacks. No equality of the model's zeroed
upper fields with physical upper fields is implied. The comparison
uses only the projection that was transferred to the isolated run.

In particular the lower read projection transfers if two isolated
returns are attached to offers, with the same early triples as their
respective physical searches. Recover guard and marks 2 through 45
by OwnerFinish.input at 1 and 4 through 47, where expected and
replacement both miss. Thus equality of the isolated typed returns
gives equality of all low saved slots. This use of common requests is
local to the owner segment and excludes the initial salt request.

ReaderFieldsIsolated2752 uses arrived_of_prefix and stored_output to
perform the glued comparison with one explicit terminal witness.

ReaderFieldsSaved2752 uses the original Front.trail and Held.left to
prove the 110 saved-slot equations. The isolated first seek and the
three entry states of one prior are the only sources in savedValue.

## A common owner entry despite different salt starts

Fix sk and m. Take any one reference startup oracle g satisfying
OwnerStartup sk m g. For a paid physical visit under h, let the
isolated template be v = evalWithAnswerFn g (startup sk m). The
comparison following a successful lower handoff may use v even if
h and g differ on the seed query. In particular the template is
chosen once for both visits. To see this, factor A5.paidTraced at
the entrance to tracedSearch. Its only startup inputs are

1. the high-memory identity of v against initialState,
2. the seed **words** in v (the two unchanged memory inputs),
3. OwnerStartup.primed, giving Primed after the initial jump.

The latter's jump is one ordinary instruction by owner_jump. Reprove
the jump under h and keep Primed, which contains no oracle. For
paid_inputs_guard use the actual paid trace under h but the high
identity from g. This proves SameInputs and guard-byte equality.
Use legal_owner, legal_left, the digit-45 bound from the constants
at v, and owner_seed at v. Apply tracedSearch with h for both
searches. This builds the physical seek and the normalized seek
together, including the prefix trace on the normalized side. No
hypothesis about h on the initial seed request is used.

Thus equal tickets, place and incoming target give literally equal
normalized starts for two runs on the same sk,m. Each normalized
prefix still uses its own physical oracle. If the two normalized
prefixes have equal lengths and agree on common permitted requests,
replay_glue and observation at zero identify the normalized first
seeks. For unequal lengths the normalization alone does not give
equal first seeks. One may instead use the typed endpoint argument
above after continuing both searches. The existential paired seeks
must be threaded through the subsequent callbacks. They cannot be
substituted for a separately chosen Front without a uniqueness proof.

ReaderFieldsTemplate2752 generalizes paidTraced to an arbitrary
reference startup and gives the equal-length comparison of seeks.

## The variable-oracle comparison at the reveal boundary

At two successful upper callbacks of the same layer, take Completed
and Back 1 on both sides and equality of the full accepted answer.
No equality of prior refusal counts is needed. Apply selected_iff,
then Completed.output at each side. For i < count l use the same
Fin index via (layer (parent l).idx).plain + 9 = count l, checked by
cases. Both stored words at 0x42000+8*i are the same unrank digit.
This is the missing equality if one keeps only Won.digits, which is
a bound.

For ht0 and ht1 the selected source address depends only on i and
the digit, using width 43 at 0x810000 and 54 at 0x820000. Equality
of the three words there suffices. For ht2 additionally identify
the leaf at 0x1100. Equal leaf and digit give equal split index,
so compare only the two words at low and low+8 and the 32-bit word
at high. These are per-address premises about the incoming banks,
independent of all addresses overwritten during reveal. This proves
equality of markValue. Composing with Front.upperSaved gives the
65 upper saved-slot equalities. The premise on accepted answers
must come from common packet replay. Merely keeping the answer's
carry would lose the digits.

For the other 45 slots the isolated projection lemma needs no
incoming-bank comparison. Transfer FixedHead from first seeks
to both callbacks via Held.left and Held.right. Across isolated
callbacks, use isolated_head on the same profile, and reduce
Ranges.head.guard and marks by expected. Field 1 takes the default,
and for i in [4,48) form j=i-2 : Fin 131. Then 2+j=i and all four
replacement guards miss. Thus equality of the typed marks gives
equality of the triples by BitVec.toNat injectivity. Transport back
by the two FixedHead facts. This needs Offers on the model side,
not merely two unindexed existentials of type Typed.

ReaderFieldsLow2752.low_projection transfers the guard and the 44
deep triples between physical states through isolated offers.

ReaderFieldsDigits2752.same_digit uses the actual successful callbacks.
selected_record compares the two- and three-word bank layouts at the
resulting address, with the split high word read at 32 bits.

## Producing the isolated Offer and joining the two slot ranges

Let the normalized template at table entry be V, with nextBank ht0 V.
For a TracedSearch from (ownerStart V σ a p y).setPC 0x69cc,
modelHigh preserves every memory word at or above 0x800000.
install_above and decode_above show those words were V's. Thus
highFrame.next and Held.rh.next give the bank bound at the isolated
callback. Transfer RingFields from the physical first seek by
pair.fixed and Held.right.triple. Move pair.prepared through Held.right.
For a successful isolated ChosenOffer use menuBounds.opening and the
bank bound, then Prepared.sources.ranges at the actual callback
answer. Package these with the moved buffers.path, header, salt
halves, links, pair, selected callback and siblings. This is an Offer
with no additional range premise. The same Held transports pair.fixed
to FixedHead between the two actual callback inputs.

For each visit take its physical callback s. A low witness consists of
the isolated endpoint's indexed Offer, its Prefix and TracePrefix and
the transported FixedHead. An upper witness consists of a Prior at s
and its HeadTrail, obtained by the two moves in Front.upperSaved.
At each layer supply the two Completed events and Back 1 at the prior's
first states, with the same answer and the selected incoming words.
Apply selected_record at j, take bytes and use triple_mark twice.
For a savedSlot n either n < 48 and low_projection applies, or choose
the unique upper layer and local j as in the preceding split.
Consequently all savedSlot locations agree. This formulation lets
each side have different layer entry states, physical prefixes, prior
objects and places. It never uses equality of the original memories.

ReaderFieldsModel2752 builds the indexed model Offer at the two
interfaces, TracedSearch with a reference template and Front.

ReaderFieldsJoint2752.saved_pair joins low_projection to upper_pair,
with Front.callbackTrail supplying a prior at each physical callback.
LowRun records the common-start trace through model selection.

## Preparation choice after audit

Use the installed family, indexed more narrowly by the current ticket.
Discard fixedPanel for this application. The message and salt seed
coordinates are holes at the end of ReaderPreparation §1. Filling them
before the ticket experiment would change the order of conditioning.

Here is the precise factorization. Freeze the exposed record in that
section. For each present ticket apply the routing and status tests of
ReaderServiceRule §1 and form the cuts granted by that ticket alone.
For a qualifying ticket store only the profile, the 144 head reads
(restricted to savedSlot in the saved component), and the 36 ordinary
sibling quotients. Take absence on a missing ticket, missing requirement
or invalid route. The salt is the first component of the ticket.
This is a table of projections, indexed over *all possible* tickets.
It need not be enumerated. No test for occurrence in the actual run
or for the existence of a physical completion is allowed. In particular
do not index the earlier generic install by just successful physical
executions. Such support could itself reveal a hidden bit.

Why the smaller index suffices for Offered: the current issue is
included before assembling the reply. Each primitive supplying one
of its cuts already belongs to the closure of that singleton. Closure
is monotone, and previous grants do not modify the label at a site.
For this use we require the installed producer to identify the selected
site on the accepted path as in R9aWriter, including current availability.
Offered imposes no equation at a discarded place. This argument
concerns payload only, leaving the panel's other functions unchanged.

More formally let a row be represented in the proof by a reference
owner callback and a HeadTrail. Erase that witness to numeric reads
before installation. For a retained visit supply the following links.

1. The non-saved coordinates, profile and sibling quotients have the
   recorded values. These are the half, quarter, winning bank and
   nonce reads, top and tip quotients and ordered ordinary sources
   enumerated in the preceding construction.
2. The record and physical owner have LowRun from one template at
   the same profile. Each common query is answered by the same
   prescribed word. A successful recorded upper callback at each
   first state has the same answer as the physical one, with its
   selected incoming words placed at the recorded addresses.

By saved_pair the two callbacks agree at every savedSlot. Replacing
the complement by zero is harmless by Agree.values. Apply Agree.packed
with the physical assembly as its range witness. KeptHead.buffer now
identifies the table result with returned T. Two visits linked to one
row thus return the same bytes by transitivity, even with different
histories, starts or completions. Apply offered_iff at each visit.
The panel function takes only the numeric projection and ticket.
Changing witnesses, secret completion, starts, options or tape while
holding this projection fixed leaves every payload unchanged, including
on unsupported calls. This is the installed preparation interface.
The links are producer duties, separate from the panel definition.
In particular an existential upper return without identification of
the first state does not supply link 2.

ReaderFieldsTicket2752 defines the projected table, its panel, present
and Sources.result. The salt comes directly from the key. The saved
component has domain restricted by a proof of savedSlot.

ReaderFieldsVisit2752 packages the reference comparison in SavedLink
and the installed producer duties in Visit. Visit.same allows two
different physical hashes and two different messages at one ticket.

ReaderFieldsRows2752 gives Trial.offered_of_row and payments_of_rows.
The latter preserves the failed branch verbatim. At a successful
branch the installed links are required only under the retention test.

## The owner trace and the salt exception

Do not infer equality on permitted queries from fixed pre-exchange
data. In the current TargetStages.permitted the seed query has first
word 2, hence differs from 3, and seed_row gives no row. It therefore
passes at every address. Two completions identical except for the
low bits of one salt seed, with starts 0 and 1 and only the second
of salts 0 and 1 accepted, have the same winning ticket but disagree
on a permitted query. This refutes the proposed intermediate
implication, without refuting equality of returned signatures.

Use a traced search and continue its model side by the trace from
first seek to a successful chosen callback. Concatenate by goodTrans.
The resulting prefix, trace, modelOffer and FixedHead give LowRun
with an actual query list. This applies equally to Front and to
TracedSearch made with a shared startup template. No equality of
lengths is needed. Retain the permission proof on this list.

Suppose two tables agree outside first words 2 and 3. Among queries
in both lists, permission on just the first excludes 3. It now
suffices to exclude word 2 on the intersection. This last property
is an extra hypothesis until the packet proofs retain it. More
sharply, if the only changes outside word 3 are at a set of seed
positions, require absence just there. With a common reference bank
on one side, concatenate this argument with the earlier upper
comparison to construct SavedLink.

The packet invariant needed by a future strengthening is immediate
at construction: PRF 1, chain and tree 0, ring 231, root and join 0
and offer 4 modulo 256 are all distinct from 2. Ordinary steps add
no query. Concatenation preserves the invariant by list membership.
Keep the startup separate because it really does ask the seed.

ReaderFieldsTrace2752 records seed_permitted, both lowRun constructors
and common_except_seed. The latter accepts any predicate of exceptional
positions beyond message frames.

Proposed later A5 revision. Strengthen the post-startup trace invariant
in good to retain word-zero exclusion of 2 alongside permitted. Supply
it at each hash step using ReaderFieldsPackets2752.OwnerPacket.no_seed
on the same tag evidence used by the nine packet lemmas. Project out
the old invariant for Clean consumers, carry the extra component
through goodTrans, and keep the separate startup trace unchanged.
This would discharge the actual-list exclusion in common_packets.
The local proof does not change good or infer this fact from it.
