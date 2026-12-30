# S11 from a winning record to the key and the released bytes

Paper proof against main 8e3160a041. The interfaces are W9's
SignLogCapIssueHalt2752 at e3faf26213 and W2's Draw.commonPack and
AtSign at 39c1e5fd19. This factors the forward arithmetic of
[Cap issuance](SignLogCapIssuance2752.md) through Reference.candidate.
It avoids a second instruction proof of verification. None of the
following uses a randomness, distinctness or injectivity hypothesis on h.

## What the successful trace has to carry

Fix one hash function h, a secret key, successful key generation with
that key at h returning pk, and a reached payment as in W9. Use the
same entry and message throughout. Put i = 2^25 − (n+1), for n draws
remaining *after* this draw. The decreasing cap limits the allowed i
but does not renumber it. The no-retry-cut and successful exit select
the winning pack of this payment. The mechanical trace must identify
the actual state and stores of that pack in the capped image. In
particular, the uncapped execution in Winner.issue cannot be applied
as a run of the capped program.

Carry a ghost record of the following values, indexed by selected
**occurrences**. No inversion of a hash is needed.

1. At top return retain both ordered children Y and the saved links
   and tip values. [Signer visit §2](Uniform2754WorkerThreeSignerVisit.md)
   couples the key and sign traversals instruction by instruction up
   to their common top choice. The inserted stores on the signing side
   preserve its input and order. Thus pk = eval h (Pk.root Y).
   [Signer slots §2](Uniform2754WorkerThreeSignerSlots.md) preserves
   both subtrees when rebasing links. Its two saved tokens determine
   the gate mark. An arbitrary function called mark is insufficient.
2. On descent retain every pair of selected children, their parent
   descriptor, position, height and ordered parent request. For every
   ordinary pair retain the equality of the two low-120-bit residues
   modulo the **parent's** matching modulus. It follows on the
   same-bucket or partner-equality branch constructing that parent.
   The final HT3 match instead equates the low 19 bits. Retain each
   selected tip's nonce, chain table and opposite tip. For the owner
   keep both half links and the selected half's two quarter links.
   These data are read from the chosen tree, including after a cache
   hit, by [Selection](Uniform2754WorkerThreeSelection.md) and
   [Lower inputs §§3–5](Uniform2754WorkerThreeLowerInputs.md).
3. For each l retain the ordered pair P_l offered to the successful
   callback for l, its actual answer and decoded word D_l. P_0 is
   the owner return pair and P_1,P_2,P_3 are HT0,HT1,HT2 return pairs.
   The launch target is the remainder of the opposite tip at l.
   This follows by descending HT3 first, then HT2, HT1, HT0, owner.
   [Signer visit §4](Uniform2754WorkerThreeSignerVisit.md) gives the
   disjoint writes preserving each target through its callback and
   each accepted word up to its reveal. Failed visits need preserve
   only persistent data and padding. Every used field is written by
   the successful visit, including both parts of the salt.

These are producer facts. A frame or range proof alone gives no equation
between sibling residues, nor between a stored mark and a chain step.
In particular Records.prior, PackInputs and a typed Issued conclusion
alone do not identify Y. Carry the above facts along the trace to the
last writers in [Signer visit §5.2](Uniform2754WorkerThreeSignerVisit.md).
The proof below starts there.

## Typed projection and the five paths

Let t = nonce (baseOf z h) (2^25) n, a the accepted answer at msg t m,
and w the typed signature of that visit. Use profile_eq and the data,
digest, place, token and field equalities of Emitted.typed, or transport
those equalities along the capped pack trace. The decoded digest equals
a by subtype extensionality. Substitute the profile equality before
projecting Wire.fields by list index. The first 144 entries are the
winning inputs and index 144+j is pathQuotient at pathMod j of the
selected opposite node. The salt projection gives t. Setting y to the
layout payload of the output bytes gives buf = wire.pack (t,y) by
layout.rebuild. No conversion of a dependent signature to y is required.

Write B = 2^120. At an ordinary edge with current x, opposite v and
modulus M, v < 131B and (x mod B) mod M = (v mod B) mod M.
Apply [path_roundtrip](../../src/VerifierPathDigits.lean). For a power
of two M divides B. Otherwise the low result is
M floor((v mod B)/M) + (x mod B) mod M = v mod B < B and the
high digit is floor(v/B). Thus Sibling.Good and the PathLast.low
test where applicable hold, and the 128-bit sibling is exactly v.
This also consumes one field when M = 1.

For short bits a1 = [lf1 ≥ 960], a3 = [lf3 ≥ 312], the successive
ordinary group lengths in increasing field order are

    4+a1+a3, 8, 9−a1, 8, 7−a3.

They total 36. The writer decrements before storing in the reverse
order. [Signer slots §4.3](Uniform2754WorkerThreeSignerSlots.md)
identifies the moduli including the short overrides. Thus each group
starts at its prefix sum and its last index, when a handoff is needed,
is the next prefix sum minus one. No wrap of Fin 36 occurs at a read.

**Owner.** F1 is the active row-45 value at degree 13+D46. Run the
guard down to degree zero. Each unary packet has the same site, degree
and input as the stored chain, including the special reduction at 34
if crossed. Induct down j from 45. The mate cut F(2+j) runs to its
zero by the same equality, with zero steps for a zero cut. The route
bit puts these zeros in their original order. For j>0 the pair packet
forms the active site one row lower and its unary suffix gives that
site's zero. At row 1 include F138, the selected quarter nonce, in the
pair packet. The mates at 1 and 0 are F3 and F2 from those actual
links. Hence RingWalk.labels gives the original ordered half zeros.
RootWords.answer uses the same position, owner and operands, so its
projection is the selected owner node. At each ordinary turn reconstruct
the mate as above and order by the low owner bit. Except for the last
turn, the kind-6 packet with the halved index and current height gives
the recorded parent. Shift and repeat. The last turn only orders.
Consequently LoadedPath.labels a w h = P_0.

**One HT layer l.** Given P_l, FirstPlain.bits reads the low 144 bits X
of the callback answer. The request has tag 4, layer, selected leaf,
tree (position shifted by 9,19,28,37 respectively) and P_l in order.
Let q,r be divmod of X by newNX l. Callback success gives
q < 128070 C_l and q mod C_l = v mod C_l for the opposite tip v,
where C = (54398,55563,55713,55304). Unranking r in the same order
gives D_l, with the successful coverage mask, by
[Upper inputs §§4–5](Uniform2754WorkerThreeUpperInputs.md).
Thus decodeList succeeds by decodeList_eq. Since F(140+l) = floor(v/C_l),
LayerFields.combined is exactly v. The tip projection gives
v < 131 times 2^e for e = (120,119,119,120) respectively, so both
tests in Cached.screen pass. The carry reconstruction uses no
ordinary matching modulus.

Column c starts at step T[c]−D_l[c] of the stored chain from the
reveal at offset 48,69,91,112 respectively. Here T is width minus one,
including width 42 at the first HT3 column. Induct on columns, then
on the number of remaining steps. At zero use the literal endpoint.
At n>0 the header fixes the same layer, tree, leaf, column and step.
A folded step uses schedule(i,n−1) on earlier endpoint pairs, with
the same zero padding. The outer induction identifies both operands.
All high bits are included in the mask. Hence the whole packet,
answer and projected next label agree. This proves that the final
three endpoints and F(134+l) rebuild the selected tip request in
Cached.packet. For l=1,2 include the second kind-9 packet built from
the first answer, the corresponding header and zero tail. The result
of Cached.children is the selected x and opposite v with the actual
leaf and tree. See [Upper trace §§4–5](Uniform2754WorkerThreeUpperTrace.md).

Put s = [leaf ≥ cut_l], cut = (512,960,512,312),
u = leaf − s cut_l/2 and r' = (8,9,8,8)_l − s.
TreeHead.result merges x,v using bit zero of u. For j from 1 through
r'−1 induct in PathFold.eval with current direction floor(u/2^j)
and height s+j. The next ordinary field recovers the opposite node
and satisfies valid. Ordering by bit j and using parent index
floor(u/2^(j+1)) reconstructs the recorded request including the tree
identifier, kind, layer and zero tail. Applying h gives the next
selected node. The base case returns some of that node. For l<3 use
one additional ordinary field at handoff, with direction floor(u/2^r').
It orders without hashing. PathFull.lower therefore returns some P_(l+1).
For l=3 the climb ends at the selected member x of Y.

**Final comparison.** The last direction is floor(leaf/256) for
leaf < 312 and floor((leaf−156)/128) = 1 for 312 ≤ leaf < 412.
In particular the top-side test is leaf ≥ 256, distinct from the
shortening test. Write v for the opposite member of Y. The quotient
F139 is floor((v / 2^19)/(5·75723)) with integer divisions. The
accepted token is floor((v / 2^19)/5) mod 75723 by the gate mark.
The top label match gives x mod 2^19 = v mod 2^19. Finally
pk.toNat mod 5 = pkSumOf x v by the packed root formula
[Alias29PkValues](../../src/Alias29PkValues.lean) and commutativity.
These are precisely the four inputs of
[Last.recover](../../src/VerifierTopWords.lean). Its candidate is v,
strictly below 131B. Thus Last.pair is Y in order, and PathLast.calculated
is eval h (Pk.root Y) = pk. PathFull.accepts_iff gives some pk.

Unfold Cached.candidate and dispatch. Substitute the owner equation
and the four successful screens in order. Each of the first three
Reference.path binds reduces on some P_(l+1), and the fourth dispatch
returns the comparison just proved. Cached.candidate_eq transfers this
to Reference.candidate. Now apply the decoded result equivalence in
Winner.issue or Emitted.round_trip and the identical verifier loader
and image for SignerLog.sub. This proves W9's verify output at the
actual packed bytes. It requires no hypotheses on service availability.

## The second equality in commonPack

Use the type of all well-ranged field vectors with their profile for
Y in Draw.commonPack, and the same split serializer for encode.
Equivalently use the wire pair and wire.pack after the following
equality of serializations. Fix the installed physical service, a
retained usable point, an active sign and the aligned prefix of AtSign.
The sign postcondition supplies success. Keep the service's admissible
lookup and mask compatibility, the common top for every tested place,
the selected higher records and the prescribed lower and upper
operands on that installed point. These are construction obligations,
not consequences of AtSign for an arbitrary Draw.

First identify the opening. Use the absolute paid indices and the
actual sequence of skips, failed visits and final payment in
[Issue log §§4–5](Uniform2754WorkerThreeIssueLog.md). At each reached
test the shared token and frame answer give the same place and gate
decision. The compatible mask accounts for failed launches and the
successful launches are outside their failure sets. More explicitly, before index i every rejected gate, history
skip and paid miss has absent option by compatibility, even on a
miss that set no history bit. The successful payment has present
option equal to the accepted answer. The moving cap matters only
for reachability. Each continuation to i certifies that its earlier
limit check passed, and i < 2^25. For j through i the sites
(base+j mod 2^92,m) are distinct since the absolute differences
are less than 2^25. Induct in ewalk with fuel at least 2^25.
At j all earlier sites have cached absence and this site is fresh.
It follows that opening returns (t,a) at i without any knowledge
of later limits. Repeating the same message computes the same
opening. This argument needs the compatible option table at the
installed point, not a service that simulates the cap.

Next append this ticket for computing the grant. For the released
view use visible labels at rel OR grant es m, pointwise. The earlier
issues and current ticket give the extended set of
[Lookup §7](Uniform2754WorkerThreeLookup.md). Repetitions have no effect
on the set. A release depends on tickets, including ones with absent
responses. If the concrete service uses the hidden lookup function
on earlier messages, recompute their tickets there. No extraction of
a ticket from absent bytes is valid. The following equalities use the
active row's records and the current grant, as in
[Deep read §5](Uniform2754WorkerThreeDeepRead.md).

| Fields | Why the service has the identical input |
|---|---|
| 0 | The current lookup gives t. |
| 1, 4–47 | The grant includes the active row-45 site at 13+D46 and each opposite site j=2 through 45 at D_j. Use the same route bits, toggling before reduction modulo 2049. The prescribed labels agree at these cuts. |
| 2, 3, 138 | The owner menu at the same higher carry returns the same selected links. The two turns give the opposite half and quarter cuts, including the fixed half zero at cut zero, and the selected quarter nonce. |
| 48–133 | The owner success gives D_0 and the three lower HT successes give D_1 through D_3. The granted upper suffixes start at precisely T[c]−D_l[c] at the corresponding selected leaf. Take all 129 bits. |
| 134–137, 140–143 | Each higher path gives its selected nonce and opposite tip, hence the same quotient by C_l. |
| 139 | The same top side selects the same saved opposite quotient. |
| 144–179 | The five linked paths give the same opposite nodes in the reverse store order, with the same profile overrides and pathQuotient. |

Consequently no required record is absent. The service and signer
use the same profile and same 180 integers by list extensionality.
Successful pack supplies all range checks. Both split strips and their
byte concatenation agree by congruence. Taking the common typed vector
as witness gives both equalities of Draw.commonPack, with some on
the service side. The proof never uses uniqueness of a verifying
signature. Verification alone could not determine the service reply.

The remaining formal interfaces are the capped trace with producer
facts above, and the installed record and release construction proving
the physical service hypotheses. In particular a bare Active predicate
and a free sign function admit the constant-none reply, so no
unconditional theorem over all Draws can fill that latter interface.
