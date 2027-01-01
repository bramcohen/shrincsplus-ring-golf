# R9 — witnesses on the placed grid

Use [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) before
exchange and its gridDest after exchange. Work on the suffix
positions 0…N−1 with N=Q−6. Use the **population** statement
installedPath2752_gates_pop of [ReaderResidual at 23348c9ae1](https://github.com/bramcohen/shrincsplus-ring-golf/blob/23348c9ae1fc23d5ff9e69b8ad77fd59474eafd0/src/ReaderResidual2752.lean).
The tape and deleted-block estimates below need population sums.
The per-exterior versions of hIb and hLb on main do not follow
by fixing the exterior, which already contains the tape.

## 1. The first inactive sign

Fix a usable copy and pair. Let Keep be the retained destination
win. Write Clear for Keep together with absence of IGen and all
indexed hits up to N. In the actual capped execution label each
issued command by its final issuing place, including all earlier
failed attempts in that command's trace. Define

* Active i means that every real signing command through suffix
  index i issued at an active place.
* Fits i means Clear and that **if** the histories agree through
  i and there is a sign there, the corresponding real command
  has the preceding B=3115008 inserted positions within the suffix.
* I means Clear and a first inactive real issuing command within
  the suffix at a common prefix, all earlier signing commands
  active and its padding present. Set I false off usability.

Use the actual padded real execution with the same tree, public
key and coins. Keep gives all-message success. By
[FirstFill](SignLogFirstFill2752.md) and the key floor every
command of the counted win fits. Erasing the padding preserves
the real continuation since the answers are ignored. Induction
over the unpadded commands puts the pad before each sign, including
the first. Thus Clear implies Fits even at a later serviced sign
after a discrepancy. This proves fits. The guarding conjunct in
Fits matters since [ILaunch](../../src/ReaderSupply2752.lean)
does not itself require Keep. A witness of ILaunch gives Clear by
Fits. Equality of states at a sign includes equality of histories.
Each preceding nondone step added one entry and done is absorbing.
Replay this common list from the initial tree to get equality at
each earlier position. Therefore every earlier real sign is also
a serviced sign and the earlier Active hypotheses exclude an
earlier inactive issue. The current failure of Active locates the
first inactive issue exactly here. This proves hIL with no use of
any future serviced continuation.

## 2. Writer on the other branch

The donor [lastWriter_grid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/23348c9ae1fc23d5ff9e69b8ad77fd59474eafd0/src/ReaderLastWriter2752.lean)
mentions machinePrograms images2752. Generalize its sign evaluation
to machinePrograms SignerLog.sub, or use diff_sign_iff directly.
Equality of sizes alone does not transport a signing evaluation.

At a common sign with Active i take the actual trace to the first
successful pack. Use the per-visit physical invariant of
[SignLogCapIssuance](SignLogCapIssuance2752.md) with the limits
and log transitions of the chosen image as in FirstFill. On the
installed 26-slot image do not assert a stop at 15. Each earlier
paid failure contributes its first failing stage to the exclusion
history, including the two bitmap cases. Thus the earlier skipped
addresses are excluded by that stage or failed the bare test.
On the successful address none of those reasons applies. For a
fixed address the upper calls and zero-base owner call have the
same decision by the record and rebase equalities. With the same
key tokens the first present decoded opening is therefore at the
real nonce index. Apply opening_eq_of_first_present with the common
low salt start and physical frame answers. The index is below
2^25, below the posted horizon and below the salt period. A
previous read of the frame leaves its reply unchanged.

Use the reached pack's profile for k_prof. For sig_real take its
emitted fields and for sig_svc the vector of
[ReaderServiceRule §1](ReaderServiceRule2752.md) at this ticket.
Prove field equality by the following disjoint index intervals.

1. At 0 use equality of salt. At 1 and 4…47 use the indexed
   deep array at the active final cut and the 44 opposite cuts.
   At 2 and 3 follow the selected owner links twice. The active
   record fixes the half and quarter indices. Their cached or
   newly computed values coincide by the cache invariant.
2. At 48…133 the four path leaves and their accepted digits agree
   in order. At each cut use the occurrence at that chain and
   degree in §2 of ReaderPhysicalPlaces. The release includes
   the current ticket. This works also at the endpoint.
3. At 134…138 read the same selected nonce fields. At 139…143
   divide the identical ordered sibling values by the same
   moduli. For 144…179 maintain the same descending cursor on
   both writers. A special sibling leaves it alone. Each ordinary
   sibling decrements once and writes the quotient from the
   selected path. The four profile cases end at 144.

Use the last write at each field, excluding later overwrites by
the pack frame invariant. Thus every physical range check also
passes on the service vector. The common profile and fields give
equal packs by sig_eq_of_fields, and the physical output is that
pack by the successful exit. These furnish hwriter, including
presence on both sides. This step uses the actual reached writer
and its store/frame lemmas. A statement about arbitrary Ring
states or two successful returns would not supply it.

## 3. GateDescentTrace

Pass from ReaderGateP to the gate with the very same T by the
Place adapter. Fix the hypotheses of [stepsOff_grid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/23348c9ae1fc23d5ff9e69b8ad77fd59474eafd0/src/ReaderStepsOff2752.lean).
Use P of the common digest scheme, xsA the actual first issues of
distinct messages in reverse order, and yA the submitted frame
answer. Keep duplicates of equal digests from different messages.
Use the final closure of gathered helpers at the submitted place.
No sign can have been inactive, by §1 at the earliest such sign.

Take A(0)=A(1)=7, A(j)=the physical Bottom.cap for 2≤j≤45
and zero elsewhere. Take At=A below 45, At(45)=13+(last τ).c
and zero above 45, with τ the submitted ticket. Define Id(j,s,e)
on the two actually traversed sites at j and their actual ranges
of degrees. It asserts equality of the verifier operand/output
at that indexed cut with the selected reference value, including
the identity of its selected index in the two menu rows. Use
false outside these ranges. At a literal endpoint use the value
loaded before hashing. There is no uniqueness claim across
unrelated sites. The ordered selected owner pair gives start.
For that initial identification use the key links off L, then
the selected HT joins and tips, the last coverage slot and folded
chain recovery, and the accepting draw at each reached address
as in [ReaderPath §2](ReaderPath2752.md). This uses the upper
verification and coverage lemmas as local inputs.

For unaryQuery at e below the applicable literal or active limit
take the verifier occurrence producing degree e from e+1. For
pairQuery take its actual ordered child call at the active limit.
These occurrences are present by the verifier loop in descending
degree order, including degree zero. Its read is in the final
history by real agreement and fit, even on a repeat. Use M for
row 0 and 1 unaries and the active half pair, Q for the active
quarter pair, and deepAt for the rest. Decoder uniqueness is
fams4_disj and the deep kind equation gives the stated successors.

Here is how to meet the apparently stronger universal implications
in the trace fields. First prove the result at the **actual first
read** using Id. A free response giving this protected output
would mark there, contradicting ¬η. Therefore the cell is
prescribed, or genuine for deep. At a prescribed cell a skipped
required input would give an indexed hit. For a half with two
hidden sides the first eligible operand is selected by FixedIn
and ValOut. On an examined match use uniqueness of the selected
output at that site and degree, retaining the ordered children.
Consequently the next Id and actual availability hold. At a
deep unary the required input is the degree e+1 value, including
the W and low-half cases. At a pair obtain both child zeros in
order. This also proves the literal at the last cut by full
operand comparison.

Availability at the actual read implies final Mem. Induct on
the grant derivation. A primitive mate uses InC.mate, the last
active cut uses InC.leaf, and two available zeros give InC.join.
Lower degrees follow by weakening the degree inequality in each
constructor. Monotonicity moves every helper to the final gathered
set. The row-zero mate at cut zero has no unary obligation.
Now the antecedent of each universal free-cell implication is
impossible independently of the trial history es₀. The Id and
Mem conclusions have already been proved, so they hold for every
es₀ in the remaining implications without transferring availability
to a fictitious prefix. This constructs htrace.

For signal, replay issues into the core, ignoring unframed padding
and preserving frame updates on repeats. At a signed frame with
the submitted salt the recovered ordered operands, cuts and
nonces give the same packed bytes by the writer and verifier
byte identification, contrary to a fresh win. Otherwise the
gathered event triggers the core signal. Use this argument under
¬η and absence of the residual when upper recovery is needed.
The signal binder itself omits ¬(I ∨ L). Therefore in its common
arguments use xsA=[] on I ∨ L and the preceding actual definition
elsewhere. By [event_nil](../../src/Uniform2752PlayerPathKeepG.lean)
the implication on that branch is vacuous. The StepsOff consumer
requests a trace only on the other branch. This choice changes
neither the physical core nor η.

## 4. Marker injections

On the full grid Z define Vₚ to be the five full genuine quarter
nonce words at each of the 4n sites of p. Retain the destination
outside Vₚ, sk, coins and indexed coefficients as projection πₚ.
Its deep bank determines the deleted addresses. Let Pp(z,p)
assert existence of a supported I witness with final issuing
place p and the same πₚ. Choose one witness for each supported
projection. Set Kc=kcOf Pp, including on unusable rows.

The marker of this witness is the entry to the first owner
launch there. A previous launch at p would have the same successful
status and end that scan, giving an earlier inactive issue if in
a previous command. Internal calls before the marker avoid Vₚ
by [NonceRisk §5](Uniform2754WorkerThreeNonceRisk.md). A previous
public read of such a cell would have hit the first unavailable
quarter input, since no ticket has opened at p. Therefore induction
on actual requests up to the marker proves identical control and
answers on **every** extension of πₚ. Stop before reading the deleted
words. The extension need not be retained. This yields the following
concrete arguments of kc_unusable_le and kc_usable_le.

* On an unusable extension map p to the chronological real sign
  ordinal in Fin (2^40) and its within-command owner-launch
  ordinal in Fin 26. The cap bounds the first. The witness bounds
  the second since each launch spends a payment and the marker
  prefix is identical. Equal pairs identify the same instruction
  occurrence on this extension and hence the same packed place.
* On a usable extension let inSign p mean that the service reaches
  the **start** of the designated command's padding on the common
  trace and processes the full interval. It suffices to agree up
  to its start, since the B answers are ignored. Take S the image
  of these designated sign positions, represented by the suffix
  index immediately after padding. Set signOf to that index.
  The same ordinal injection bounds each fibre by 26. For t∈S
  and b< B put padSlot(t,b)=t−B+b. The first-fill fit on the
  projection witness puts the interval in [0,N). All these slots
  are Star even in the cache. Distinct serviced signs have
  disjoint intervals by construction of the padded tree, so
  equality forces t and then b equal.
* For a remaining p take midSlot to be the least service index
  before the designated padding with a middle hit at p. To see
  existence replay the witness through that prefix using the
  extension's own service. Recover the upper chain in class order,
  upper records, key and deep labels from the common destination.
  Earlier issued tickets lie elsewhere. The current grants there
  and their earlier active payloads agree by the writer argument
  applied to those completed invocations only. Framed answers are
  the same physical words, and cache hits repeat the common first
  answers. Seed tests and deep and quarter availability are fixed
  by the common bank and processed tickets. Other places have
  unchanged records and upper availability uses no future ticket.
  Thus at an uncached query only a middle hit at p can newly prevent
  agreement. Without that hit, even if the new prescription status
  differs, the exchange on this extension gives its destination
  answer, unchanged before the marker. Induction would reach the
  padding, a contradiction. A middle packet identifies one packed
  place, proving midSlot injective.

Consequently hKb holds by summing these pointwise inequalities
over each pair grid. The middle count is the sum of occurrence
indicators as in ReaderLiveCounts, not just a union indicator.

## 5. The two population sums

Use ε equal to the unusable mass. Counting copies gives hε by
CM and rep, with zero-mass keys contributing nothing. For hI_pop
take Bad the complement of the simultaneous event G of NonceRisk
§1. On the installed law it costs at most 2^−1500. For each p
take BaseGood to mean G and existence of the projected witness.
Take Ip to be repeat p on the full menu lists, whether or not
that extension is usable. An inactive successful issuance has a
repeat on examined indices, hence on those lists. This gives
hCov, and Pp holds on all completions of a good projection.
The deleted words remain independent uniform given πₚ before
any success restriction. Indeed the installed PRF addresses
are disjoint, and the removed sites are determined by the
retained deep bank. For fixed bank and complement each tuple
has the same number of underlying assignments. NonceRisk gives
the fraction at most 119808 f with f=2^−128.

To implement splitP on the uniform copies, group Z by πₚ and
then by the deleted tuple. The installed marginal with coins
and ρ gives equal cardinalities in the second grouping by the
preceding equality of masses. Keep ρ in the PM identity of R8
by performing it at fixed ρ, before its last sum. At each
positive projection b let m(b) be this cardinality at the
all-zero tuple. Set Base p=Σ b, Fin (m(b)) and Vp p to the
ordered tuple type, ordered by site then nonce. For (b,i),v
return copy i via a cardinality equivalence onto the fibre (b,v).
The inverse projects and takes the inverse index. This constructs
splitP independently for each p. No tape is fixed in this
argument. Apply hI_of_vp_fibers.

For hL_pop keep the independent suffix tape as a literal factor
when making R8 copies. Copy the pre-tape choices and conditional
completions first, then take the product with Tp N, also on
unusable rows. Recompute the exchange for each tape. This is
the equivalence of hL_of_tapes. At fixed remaining data and pair
take L false off usability, otherwise the linked exceptions of
[PlayerResidual §5](PlayerResidual2752.md). For tape_linked_sum
use Nonterm i for a first free nonterminal matching the specified
intermediate. Its predictable test costs at most f² by varying
word i. For PairEv v u with v<u take the union of four cases,
using a,b,c for the chronological indices of the first reads
of the named stages, in stage order.

| Case | (v,u) | Required match |
|---|---|---|
| double b<a | b,a | terminal at b then link at a |
| triple c<b | c,b | terminal at c then link at b |
| triple b<a<c | b,a | link at a then terminal after a at successor of b |
| triple b<c<a | b,a | terminal between b and a at successor of b then link at a |

Require the relevant free first reads. These cases cover every
inversion, proving hcov. The link to the fixed earlier query
costs f² since the packet recovers the full intermediate. A
terminal at a fixed time costs h₂ or h₃ by the local target count.
For an interval, the successor of b is fixed just after b.
For each later index its first-read indicator is determined
before that word. Sum the conditional terminal bound times these
indicators. Their sum is at most one. For the last case condition
on the prefix before a to pay the last link. This gives hpair
with f²(h₂+3h₃), and the donor scalar lemma gives 6N f².
Neither estimate asserts small probability conditional on the
already realized service tape.

## 6. Scope and cost

No additional µG. Use finite fibres, not full-grid enumeration.
I estimate 500–900 lines for the launch guard, ordinal maps and
fibre equivalences, 500–1000 for the linked-time bounds and
900–1800 for writer and descent adapters given the local simulation,
projection stability, nonce-risk and output identification lemmas.
Those local inputs, in particular the reached store and verifier
traces on the log image, are not Lean consequences of the donor
wrappers. Their separate transcription cost is excluded.
