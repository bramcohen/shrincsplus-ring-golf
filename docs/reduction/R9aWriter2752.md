# R9a on the capped writer

Against 73bd655a6, at the binders of
[gridBounds_of_gates_pop](../../src/ReaderPopulation2752.lean).
Use the installed data of R7, the joint copy of
[ReaderGridTransfer](ReaderGridTransfer2752.md) and the producer facts
of H1s, W8 and B. These are dependencies. In particular neither
ReaderGateOff alone nor CapIssue.Statement supplies the producer facts.
Below are the projections to retain while constructing those inputs.
The argument stops at the current issue. The subsequent verifier
history and descent use ReaderVerifierRelease2752.

## Named inputs still open

The following boundaries apply to the Lean transcription on this
branch. The later arguments describe how to supply the inputs.

* Exclusion in ReaderWriterReplay2752 assumes ReplayFacts for the
  visit and stage comparison, Owner for owner presence at a retained
  place after both upper passes, and positive for the existence of a
  successful visit at each retained place. None of these three is
  proved here. In particular, Owner transports isSome across changes
  of salt and digest at that place. No equality of returned payloads
  follows from that transport.
* Both lastWriter and split in ReaderWriterActive2752 take Inputs.
  Through Prepared and Payments this includes Offered. At a retained
  offer, for every Tail, Offered already requires a signature v with
  payload equal to some (pack v) and VerifierRelease.Fields v for the
  attached path. Deriving this service-side equality from the installed
  data remains open. The two theorems use it.
* The indexed invocation invariant is a paper argument only on this
  branch. See [ReaderIndexedPackets](ReaderIndexedPackets2752.md).
  The numbering argument below does not establish the invariant in Lean.

## One honest execution

Fix the usable copy and **both** coordinates throughout. Abbreviate
the gate destination by h, the secret by sk = key a s and the service,
padded tree and labels by p,t,x. Use pg = machinePrograms SignerLog.sub.
Here SignerLog.sub_eq is rfl, including the sign image. Only the
15-payment branch of [ReaderR9Proof](ReaderR9Proof2752.md) applies.
Write g = restriction of h to D. Keep is the conjunction

    ¬ failed SignerLog.sub D sk g
    let w := execute h c (count (after pg sk adv) 0) 0
    w.1 = true ∧ w.2 ≤ Q

with exactly the selected private tape c. Use X = R on each selected
leaf, including unusable copies, as in ReaderGridTransfer §1. Thus x1
is by cases on an indicator. On usable copies hX is equality. Indeed
extend D ∅ g agrees with h on D. For every honest computation and
the counted continuation use the query cover in R8. Induct on the
covered computation, keeping the same counter and coin cursor. A pure
leaf is unchanged, a coin reads c at that cursor and advances it, and
a hash reads the same word by coverage and continues at the same
branch with one additional call. This proves equality of the ordered
query lists too. For the honest test first eliminate the double
negation in ¬ failed, then specialize to each m. Unfold honest at the
keygen and sign binds. A missing key or a missing signature makes
success false. Hence for the installed pk and every m we get

    evalWithAnswerFn h (pg .keygen sk) = some pk
    ∃ z, evalWithAnswerFn h (pg .sign (sk,m)) = some z.

The pk in PhysicalTag is this very output by the installed key identity
of R7. No averaging over messages or private coins here.

Apply successful_sign_calls_of_boot (SignCallFloor2752, a7dbb8760)
using physicalBootGoal (SignLogBootComplete2752, a34a36085) to each
such sign. Use the conclusion 3217187, without a stronger internal
estimate. With the 380724 keygen lower bound, under_exact and compile_eq
give, for u = compile pg (underCap adv (Q-2)) c pk and v = Raw.eval h pg sk u,

    v.1 = true ∧ 380724 + v.2.1 ≤ Q.

Let B = 3115008 and N = Q-6. The following stronger transcription
target concerns Raw.eval, with arbitrary unpadded u. Let issues es
count list entries matching Event.issue, including repeats.

~~~lean
let v := Raw.eval h pg sk u
let w := Raw.eval h pg sk (ReaderService.pad starQuery 3115008 u)
w.1 = v.1 ∧
w.2.2.length + 102178 * issues v.2.2 ≤ v.2.1
~~~

In fact the event list is flatMap of the substitution read ↦ [read],
issue ↦ replicate B (Event.read starQuery (h starQuery)) ++ [issue].
Induct on u. For an ask specialize at h q. For a sign induct first on
the number of ignored reads in reads, keeping the sign subtree fixed.
Then use the induction hypothesis at the actual optional reply and
B+1+102178 = 3217187. Done has empty trace. This proves the display
even when the same m occurs twice. Thus the padded run fits N. The
chronological issue subsequence is the log of the capped interaction
by induction on playerTree (coins silent, hashTree in finish has
only reads). It has length at most LIFETIME by within on this win.
The reverse history at step i of real is the reverse of take i of the
padded trace, by induction using follow, including the absorbing tail.
This supplies the honest invocation prefix for the release proof.

## Structural room and the launch

There is a simpler independent proof of padding room. In the notation
of ReaderSupply the following holds for every service, including after
a divergence. Here u is arbitrary and t = pad starQuery B u.

~~~lean
∀ i, IsSign p t x i →
  B ≤ i ∧ ∀ b < B, Star p t x (i-B+b)
~~~

Generalize to an arbitrary starting history and release map at absolute
time j, with subtree pad starQuery B u. For i ≥ j strengthen B ≤ i
to j+B ≤ i. Induct on u. Done stays done by induction on i-j. At
ask, i=j is impossible and the successor has the padded continuation
at the service answer. Apply induction at j+1. At sign, induction on
b ≤ B gives the remaining reads count B-b at j+b with existential
history and release. For b<B this is an ask, exactly Star since
padding = starQuery. At j+B the command is sign. Later times use the
induction hypothesis at j+B+1 on the service reply with updated
history and merged release. Instantiating j=0 proves the claim.

Write A i for real pg sk h p t i = Run p t x i and E for gridIE on
this copy. Use exactly

    Clear := Keep ∧ ¬ IGen sk p t x N ∧ ¬ ∃ j < N, E j
    Fits i := Clear ∧ (A i → IsSign p t x i →
      B ≤ i ∧ ∀ b < B, Star p t x (i-B+b)).

Thus fits follows without a claim about the cost of a disagreeing
continuation. For each sign command let its place be the packed place
of the physical issued ticket defined below. Active i means that at
a sign this place belongs to K(f), the kept set of the usable mask.
Use true at nonsigns and false on a sign with no successful result.

For a returned buffer z use its actual wire.salt, read the frame
at (wire.salt z,m) under h and take the place component of
Draw2754P.read at that answer. This defines place independently of
any choice of a derivation. At a usable copy define I_p for place p₀
by the following conjunction, and set it false elsewhere.

    Clear ∧ ∃ i < N, (∀ j ≤ i, A j) ∧ IsSign p t x i ∧
      B ≤ i ∧ (∀ b < B, Star p t x (i-B+b)) ∧
      (∀ j < i, IsSign p t x j → Active j) ∧ ¬ Active i ∧
      (∃ m k es rel z, Run p t x i = ((Raw.sign m k,es),rel) ∧
        evalWithAnswerFn h (pg .sign (sk,m)) = some z ∧ place m z = p₀).

Set I = ∃ p₀, I_p. In ILaunch, unpack Fits for Clear and the pad,
use prefix_agree on A i and specialize the all-message result to m.
Choose p₀ = place m z. This proves hIL. Equal sign commands at i
have equal m by constructor injection. Two such witnesses must have
the same i by earlier activity in each, hence equal p₀ by determinism.
The actual issued visit below supplies the owner launch at that p₀.

## Retaining the missing scan facts

At an actual successful invocation take z₀ = initialState sub .sign
(sk,m), T the successful halt and mark from the installed top at
boot. Put a u = h (SaltWire.index z₀ h u), b u = Digest.pick mark
(a u). Use the following strengthening of [dispatch](../../src/SignLogCapIssueRoute2752.lean)
at d : ScanAt z₀ tree h mark fs i j s, inside its existing existential
over the route endpoint t.

~~~lean
(selectPhys mark fs a = none ∧
  ((ScanAt z₀ tree h mark fs (i+1) j t) ∨ t.pc = 0x136c)) ∨
  ∃ p, selectPhys mark fs a = some p ∧ Paying s t i a p
~~~

Here a denotes a i. Retain the pick equation in the direct skip and
the discarded first projection of the history miss in the marked
skip. Use the exact direct and marked preservation lemmas before
hiding fs in Ready. On the live branch preserve fs literally. On
the closed branch retain the actual rejection evidence from Cut.
For zero after a payment similarly keep (p,failedStage row)::fs
through Scan.write, after_write, slot_more, resume_steps and the
live guard in [retry](../../src/SignLogCapIssueRetry2752.lean).
Replace the existential Ready in this derivation by ScanAt at that
list before weakening. The list length increases only at this write.

Carry Arrived s h T and Halt T throughout. Peel the deterministic
boot and scan steps and the actual HASH using Arrived.peel and
peel_hash. A rejection suffix is impossible by peeling to its final
non-successful instruction. At payment use the physical searches of
H1s and W8 **before** their projection to RowSupply or FinalOutput.
Retain each Report with its search and the actual prefix to the
caller. For status one at a higher stage follow layer_next with its
Handoff, retaining the operands and stored siblings. At the owner
follow the actual seek and callbacks, peeling a positive segment
on each repetition as in search_loop_ticks. Status four goes to
rejection by caller_four. At the first zero use lower_back or the
corresponding owner Back and caller_zero. This is the failing row.
Retain the zero's search witness together with the earlier ones.
On selected return keep [Offer and witness](../../src/SignLogSelectedWitness2752.lean)
before selected_result, including the existential path, head, salt
and Tail. TypedSig.halt and determinism identify its packed output
with the actual buffer. This extraction uses the supplied physical
trace on this invocation only. A bare status zero says nothing
about other invocations.

Here is the additional invariant avoiding any reconstruction of
the prefix from the final failure log. Use the four finite stage
codes in order third, second, first, owner. Take address to be the
corresponding suffix of the place (one through four components,
tagged by length), so address equality is PhysSelect.addrEq. Let
paid u l mean that the scan from z₀ at absolute index u reached a
paid visit ending in that first failing stage, with the above search
witnesses. In Scan take place = b, retained = membership in K(f)
transported to physical places, answer u = (a u).toFin. At entry
to the next scan keep

    fs.length = j
    ∀ e ∈ fs, ∃ u < i, b u = some e.1 ∧ paid u (code e.2)
    ∀ u < i, scan.Missed u.

Induct on remaining scan fuel 2^25-i. The initial history is empty
by length zero. ScanAt.active gives j<15 and i+2^21*j<2^25, ruling
out zero fuel. For a miss at i with b i = some v, unfold
selectPhys and Option.filter. The excluded witness gives e ∈ fs
at the same address. Use its earlier index and symmetry of suffix
equality in the right arm of Missed. A missing bare pick is vacuous.
A zero adds its own i and stage to the history proof, using
selectPhys_some, and satisfies the left arm of Missed. In both
cases weaken old bounds to i+1 and recurse. A selected return at i
ends the induction even if the winning place is inactive. Each
payment has its pre-increment j as ordinal, hence a launch ordinal
in Fin 15, also embeddable in Fin 26. Count one entry to the owner
per payment, keeping internal callbacks as separate trace positions.

## Exclusion assuming ReplayFacts, Owner and positive

For Scan.excluded suppose a retained v matches the failing address.
Use the four successful records for v from the usable preparation.
Compare the actual failed visit with those records only through the
failing stage. The address at every preceding stage agrees by
projection. At the top the input is fixed by the generated key and
the installed top. After each higher success the matching offer and
ordered operands give the same selected output and hence the same
incoming carry for the next comparison. For a single comparison
induct through the examined requests of the successful record.
Equal state here means the same logical input, candidate cursor,
live slots and examined entries, ignoring scratch and the absolute
salt counter. Each ordinary computation preserves this relation by
the producer equations. For a hash use the following cases.

* At the higher layers use the true indexed packets below and R7's
  prescribed offers and joins at their matching operands. Equality
  of a layer number alone would miss the incoming operand.
* At owner equality of addresses is equality of the whole place.
  Use the deep bank at the genuine index, and at a quarter the
  unchanged header and nonce with the two ordered zero operands
  replaced by their genuine Z labels. The Q rebase returns the
  entire recorded reply. For a unary or half use the examined
  candidate with its actual indices. Evaluation at the selected
  and fixed labels gives the actual operand tuple. UniqueM forces
  this very lifted reply. For all remaining examined calls use R
  at the fixed query. In the search induction a cache hit uses
  the stored value at that same index, a miss extends it by this
  reply. The next bank uses its real initialized prefix. The
  ticket-dependent opening uses the resulting links after selection.

Thus each compared test takes the same branch, including the first
successful selection. A failed search would have to pass over that
very selection. This proves excluded. The argument only needs the
successful record on the matching side and uses no equality of
unexamined cells. For the first-inactive marker, two actual owner
launches at the identical place likewise have identical search
decisions at fixed h by deterministic replay of their common inputs
through selection, even without a kept record. A previous such
launch would already issue there, contrary to the first issuing
index or earlier activity. The no-deleted-read projection in
[ReaderLaunchWitness §4](ReaderLaunchWitness2752.md) can therefore
stop at this launch before its first deleted request.

For transcription use ScanAt.direct_exact, ScanAt.marked_exact
and failure_exact for the live postconditions. In failure_exact
keep the Steps before the conversion to ExitLink when peeling.
For a closed guard peel the steps of the original dispatch or
refusal to 0x136c. In particular no proof of a converse to
RowSupply, which hides the identity of the failed visit, is needed.

## Indexed invocation invariant on paper

Use the Ix, X, packet and exact_tp of
[ReaderIndexedPackets](ReaderIndexedPackets2752.md), with scatter
of the installed raw refresh and w at the distinguished occurrences.
A useful stronger conclusion for each valid a is

    (classified cls (queryList h (allTrees sk)))[a.num]? =
      some (packet r w a)
    h (packet r w a) = w a.num.

The second equality is the R7 placed value transported by the
preservation of refresh and true packet replies. Here is the count
for the first. The respective numbers of classified occurrences
per leaf and in the whole layer in order 3,2,1,0 are

    41 + 21*42 = 923       412*923                  = 380276
    21*53 = 1113           412*512*1113             = 234780672
    22*42 = 924            412*512*992*924          = 193352957952
    21*53 = 1113           412*512*1024*512*1113    = 123092688961536

Thus total is 123286277080436. These are scheduler positions.
They are not extra calls charged to a single sign.

For the list proof generalize over the already executed prefix.
At chainL step s the classified prefix has length idxL l t i c s,
the accumulated prior endpoints are ends r w l t i c and the current
node is X r w l t i c s. At zero remaining steps the returned list
is the singleton current node. Otherwise queryList_cons gives the
specified packet at that offset by cls_step, and the reply advances
X by one. This argument is valid even for an edit that only guarantees
the reply at a packet once seen, because the head occurrence is
established before consulting its answer. At the chain boundary
append its last node and apply offL_succ. At a leaf boundary add
perLeaf and refresh exactly on i%12=0. The indexed refresh replies
give co by queryList_bind, and cls_prfL adds no classified positions.
Otherwise (i-1)/12=i/12. At each tree and layer boundary use the
products in the table. This proves the two conclusions by nested
induction on remaining counts, starting with empty prefix. Apply
first to zero words and zero refresh for the distinguished queries,
then all_placed and the installed refresh identity for the placed
table, then the preservation argument for h.

For an actual signer invocation restrict this invariant separately
at each physical leaf construction supplied by the producer trace.
Start again with empty ends at chain zero of that leaf and the
coefficient group for its own tree and leaf number. Induct on
physical steps within each chain by the same predecessor equation.
For degree zero use startOf. For degree d>0 read the reply at step
d-1 and apply chainNodeOf. At the endpoint there is no next query.
This matches the actual chain array to X even for the exceptional
HT3 first width. If a group was partially cached, use refresh
agreement for the initialized portion and extend it in order.
A repeated construction has its own position in the chronological
trace and the same indexed data. One must not infer that the actual
signer traverses the allTrees enumeration or use set cardinality
for invocation counts.

## Proposed supply of Offered for lastWriter

Use nonce_index and the installed start equality to identify the
frame at u with (d.line (r m) u,m). The good/layout/token comparison
in Digest.pick is the bare decoder test with the installed mark.
The R7 message-cell law therefore gives

    H (d.line (r m) u,m) = scan.cell u

up through the selected index. Indeed on an assigned cell read the
installed decoded option. On an exchanged free frame both the old
and new raw answers decode to none. This argument is at the
destination, even for earlier frames queried by the player.
At selected i, selectPhys_some gives the bare pick. SaltWords and
the packed output identify the salt with d.line (r m) i, hence the
packed place with place m z. The index is below 2^25 and d.T.
With Active the live clause holds. Combine the prefix invariant,
cell equations and live clause in SignerLog.Reader.Winner and apply
Winner.lookup. This is the first present opening, including on a
second invocation of the same message. Its salt identifies the
index uniquely since addition cancels in Salt and 2^25 ≤ 2^92.

At a common sign state use [LogStep.sign_step](../../src/SignLogReaderStep2752.lean).
The currentView merges the grant before the sign. In the empty
coordinate specialization of [ReaderServiceRule](ReaderServiceRule2752.md)
the annotated fold adds the current opening to all processed ones.
Induct on earlier issue entries using monotonicity and idempotence
of closure to identify its union with persistent availability.
By prefix_agree at this command these entries are the actual prior
ones. The current primitives alone already supply its demands, so
this proof of lastWriter needs no earlier activity assumption.

Take the selected witness path once and keep w = f.ok.head.attach
path. Construct the service vector at that same profile. Fill
[VerifierRelease.Fields](../../src/ReaderVerifierRelease2752.lean)
as follows.

* salt is the low and high equality from witness. guard and the
  44 opposite deep marks at fields 4 through 47 use the genuine
  bank at active degree 13+D₄₆ and opposite degrees D₂ through
  D₄₅. For fields 2 and 3 follow the two owner links in observed,
  using the selected half and quarter and their opposite cuts
  D₀,D₁. The successful record comparison above fixes these links
  and the cache values. These give all 46 mate equations.
* Apply the chain invariant at T-D on each accepted path leaf in
  layer order 0,1,2,3. The recording of the first accepted offer
  fixes its digits and nonce. The offsets are 48,69,91,112 with
  lengths 21,22,21,22. Split off absolute field 133 as lastTip
  with the 120-bit low part and radix 262. Only fields 48 through
  132 belong to the upper part of marks. This gives the four
  leafNonce equations at 134 through 137 too.
* The selected quarter nonce gives ringNonce at 138. Use the
  recorded opposite top and four opposite tips in their physical
  order and divide each by the corresponding modulus for top and
  leaf at 139 through 143.
* For path use [tail_sources](../../src/SignLogSelectedSources2752.lean)
  with Earlier, ZeroPads and the sibling bounds from the producer.
  Induct over the selected links with the common cursor starting
  at 180. Special siblings consume no ordinary position. For an
  ordinary sibling both cursors predecrement and use the same
  ordered source, hence the same pathField at cursor minus 144.
  After HT3, HT2, HT1, HT0 and owner the cursors are respectively
  173+b, 165+b, 156+a+b, 148+a+b and 144 for the profile bits
  a,b. The consumed intervals are consecutive and cover all 36
  positions. The preserved triples of Earlier and the selected
  Tail keep the last write at each position.

These equations also transport every range check from w to the
service vector before it is packed. Thus its optional result is
present. Apply same_bytes and the physical packed output equation
in sign_step to discharge lastWriter. This proves the five R9a
projections under the stated installed producer dependencies, with
the actual selected witness available for the later R9b history.

## Constructing Plan.excludes from ReplayFacts

Here is a more precise interface for the exclusion step. Use
[SignRowsReplay](../../src/SignRowsReplay2752.lean) at the same h
on the two visits. For a word stream a and salts sa define

    failed i f := ∃ p, pick mark (a i) = some p ∧
      evalWithAnswerFn h (visit (sa i) (a i) p) = Sum.inl f.

For each retained v supply one (t,b,o) with
evalWithAnswerFn h (visit t b v) = Sum.inr o. By compose and
Stages.compose_eval the two evaluations are outcomes. The exact
target for arbitrary visits at p and v is

~~~lean
(fail : (S u y).outcome h p = Sum.inl f)
(good : (S t b).outcome h v = Sum.inr o)
(same : addrEq f v p) : False
~~~

Use this one local owner input in addition to ReplayFacts. For a
retained p and any two tickets at p passing all three higher stages,
the two r0 option presence bits coincide. In fact a one-way
implication from the witness ticket to the failed ticket suffices.
No owner equation is required for a nonretained place.

Expand good in order. A false flag would give inl, and after three
true flags a missing owner value would do the same. Retain the three
flag equalities and the presence bit. For third use ok3 at v,p.
For second rewrite the input of r2 at v to the input at p by carry3
before ok2. For first use shares_up 1 2 for carry3 and rewrite
the incoming r2 result by carry2 at the common input before ok1.
In each case Phys.failed supplies false at p, contradicting true
at v. For owner substitute v=p. Stages.passed on fail supplies
the other three flags. Transfer presence and eliminate the none
arm in the expansion of fail. This proof specializes only five
ReplayFacts projections after compose and never invokes a change
of tape. Finally at a failed index the two bare picks identify p
by option injection. A retained v would give good and the displayed
contradiction. This constructs the excludes field without making
it an additional assumption on every failed index.

## Numbering directly from the classifier

For the number and seenClass targets of
[ReaderIndexedPackets](ReaderIndexedPackets2752.md) one can omit
the inverse by division. Use the actual order theorem good_all
as a surjectivity certificate. In particular the proof uses the
compiled scheduler even for the last index.

For a valid Ix a, nest its number in the half-open intervals
bounded by successive chain offsets, leaf multiples, tree multiples
and layer starts. For the chain use offL_succ and a.hs. Enlarge
to perLeaf by offL_mono at c+1 ≤ chainsL. Apply monotonicity of
multiplication at i+1 ≤ htN and t+1 ≤ treesL. By the four endpoint
equations in the table above, each layer ends at the next start,
with layer zero ending at total. These bounds show a.num < total.
For equal numbers disjoint layer intervals force the same layer.
In one layer strictly ordered tree indices would give disjoint tree
intervals by monotonicity. The same argument fixes the leaf index
and then the chain by offL_mono. Cancel the common base to determine
the step and use proof irrelevance.

Conversely take k < total. Fix any sk and oracle, for instance zero.
By good_all the classified list has an entry q at k, and ordered_get
gives cls q = some k. Split classifyQuery q. All constructors except
wotsChain have clsK none. In that case the false branch of the guard
is also impossible. Use its five conjuncts as the Ix bounds and
inject some to get a.num = k. This argument proves number at all
indices without a search and without unfolding allTrees.

In fact on every tape x the following stronger occurrence test holds
at any q with cls q = some k.

~~~lean
(classified cls (queryList x (allTrees sk)))[i]? = some q ↔
  i = k ∧ k < total ∧ (allSched sk).tp k x = q
~~~

Use ordered_get and the classified length in the forward direction,
then compute getD on some. Conversely k < total makes the lookup
some and the tp equality determines its value. Membership in the
unfiltered list is equivalent to existence of such i since the
given q passes the filter. This gives seenClass and explicitly
identifies the unique classified occurrence.
