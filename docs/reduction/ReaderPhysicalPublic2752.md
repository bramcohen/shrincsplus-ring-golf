# Public answers in the two-hash owner walk

Continue ReaderPhysicalCold. Write q = x.h, g for the hash of the
right suffix and p = x.p. The exact extra hypothesis for the
following rules is

    ∀ Q, PublicAt p Q → g Q = q Q.

For a common ordinary member H, use Eligible on the left to get
q Q = H Q. On the right use either Eligible again or DirectGate.read
with the right attachment, Keeps, bank inclusion, Fixed and
PublicAt's Direct field. In the latter case g is the installed
table and H the ordinary one. Transport eligibility to this member
before these applications as in ReaderPhysicalEligible. No other
leaf's direct comparison is needed.

## Classification

PublicAt is the paper definition at bb74e07c2 in
docs/reduction/ReaderPhysicalEligible2752.md lines 16–17. It means
DirectGate.Direct Q together with Away z Q for every z ≠ p.
The Lean inputs at bb74e07c2 are in src/SignLogPacketClass2752.lean
lines 62–66 (Alias29.U2752.SignerLog.Scan.TargetStages.Packets.classify_of),
src/Uniform2752PacketClassifier.lean lines 57–58 and 67–87
(PacketKind and classifyWords), and src/Uniform2752ReaderPlaceLayers.lean
lines 138–144 (Uniform2752.Reader.PlaceLayers.clsK and cls).
For Direct, offer and read use src/Uniform2752NonceDirectGate.lean
lines 58–71 on bramcohen/astra-w22-nonce at b037832bd.

A sufficient condition for PublicAt p Q is

    permitted (.leaf p) Q ∧ Q.1 = 0 ∧
      (w0 Q % 256 = 4 ∨ w0 Q % 4096 = 1280 ∨ w0 Q % 4096 = 1536).

Indeed any row equality at another leaf contradicts permitted's
second conjunct by injectivity of leaf. In the first residue case
use DirectGate.offer. In the others w0 Q % 256 = 0 and
w0 Q / 256 % 16 is respectively 5 or 6. Use Physical.word_zero
on w0 and 256 dividing 2^64 to transfer the tag to Q.2.toNat.
Rewrite PlaceLayers.cls by Packets.classify_of using w0 Q ≠ 3.
In classifyWords the zero tag skips the 231, 1 and 4 branches.
The first special word gives .pkMerge. The second special
residue gives .pkRepeat0 or .pkRepeat1 according to bit 33.
If neither applies, kind 5 gives .bgsOwnerRoot and kind 6
gives .bgsMerkle before the kind-zero test. Each of these
five constructors reduces to none by the wildcard clause
of clsK. Only .wotsChain has a nontrivial clause. Thus the
third Direct field follows independently of the second word. This proof uses the DirectGate of
b037832bd, including its cls exclusion.

Each use below has Q.1 = 0 definitionally. For the root use
SignLogA5MenuRoot.allowed and its tag calculation by query_word,
words and tag. For a join use joinAllowed with the header residue
and tree, retaining its w0 calculation by TopHash.pairWords.
For the offer use OfferAt.allowed and the same calculation on
its first word, namely p.1.val * 4096 + 4. These checks do not
refer to success or to a chosen digest.

## From the two sides to a new row

Parameterize Sides.ResultPair, Joint, Append.Extended and
BornExtended by q and g. In fields about the right invocation use
Back g, Result g, reply g and plan g. Keep all left-only
history, growth, RootQuery and Birth fields at q. Use good g
on the right for the execution conclusions. The starting states
may have different saved values except where the original
hypotheses equate them.

In Sides.runBorn use setup with quiet q and quiet g, then
ReaderPhysicalCold at bothBorn. At its exit l,r, move OfferAt by
the spill and the two input copies. With hx and hy for the two
actual half slots, common identifies the Cached.query values by
the live roots and position. Apply the preceding public equality
at l to this common query. Run root separately at q on l and g
on r with the same pointers. Both answer walks finish in 50.
Unfold OwnerMenu.reply and Menu.rootRequest. Rewrite the four
selector equations from selectors, the equal args, the common
query and its answer equality. This is exactly the mixed reply
equation. Keep the two original Back witnesses, each for its
own hash. Move the paired cache by X.keep and Y.keep. The left
RootQuery uses the same two cases on the side, the live witnesses,
the left selector equations and the root fields of X.keep.
The time bound after credit is 29 + 176 + 50 = 255.

In commitPairBorn unfold plan and rewrite the mixed reply equality.
sameSearch on Rows gives equality of the complete plans, including
the found index. Use resume on each Back independently. Rewrite
lookup_eq on each side, then the equal plans, saved x7 and both
zero pass words. This equates the costs. For every prior row
k < n use prior twice, rewrite the right plan, and extendOld
with the common subset. At k = n both destinations reduce to
w (a+32*n). The first two root fields and label agree by the reply
equation and the twin by the plan equation. At each link index
0 or 1 use the appropriate common slot from ResultPair.links and
rewrite each Result's corresponding selector. These are precisely
the fields of appendNew. The outgoing x26 agrees by the incoming
equality in the none case and by the common index in the some case.
Compose the left stable cells and fresh cells by joinCell, and
advance the left growth through tipPreserves exactly as in
ReaderOwnerAppend. The bound becomes 255 + 7*n + 9 = 264 + 7*n.
This constructs the mixed BornExtended, with no equality of
unselected captures.

## Joins

In both SignLogA5MatchPair and Context.childPair keep the existing
op.request equation request t = request s. Its inputs are the
matched pointers, common children, headers and tree. Use the
header residue in the former from the tag hypothesis after
rewriting l.hit.ptr and in the latter from JoinHeaders.residue
after rewriting the left descriptor. Thus the left join is public.
Run l.run at q and z.run at g, or the respective childEntry calls.
Rewrite the right output records by request equality and the
public answer equality. Do this on the records used in twins,
stored or pending, leaving the actual right execution trace at g.
The singleton lists of requests in OwnerWalk are permitted by
joinAllowed and congruence. The ordinary case still has its two
individual bounds 7*c j + 55 and the child case takes 42.
The Staged and left WriteAt witnesses have the left answer as
before. In particular veto and x26 comparison use the actual
stored words after this rewrite.

## Offers, including failure

Use Roots.agree with the common OfferBase and Held to obtain
OfferAgreement s t. As in Cross.offerPair the two Ready proofs
use the respective station, tables and nonzero number. The second
OfferAt is obtained by moving along Held.right. At its query
we now have g (query t) = q (query t). Run goodTotal with q and
g respectively. Keep each resulting path at its own hash, including
the actual right permitted trace. Rewrite **only** the right
response and its conditional cheap bound by that equality. Now
both responses have the exact types required by OfferAgreement.paired
at q. In particular the original right Done at q in the select and
again hypotheses of Cross.offerPair is legitimate at this query.

For detail, query t = query s by agreement. After substitution
the common target at 0x18f0 gives the same drawn predicate.
The decoded screen depends only on the common answer. Padding
at 0x18f8 is equal, so the comparison after adding one also agrees.
Hence status is equal. In response.casesAt replace veto by the
given iff and count by the common number. The two branch tests
are now identical and in the same order.

* Status one without veto gives two Done with register x10 one.
  Use the two original typed proofs in Cross.offerPair. The
  right proof takes hash q because Done was rewritten, and the
  path to the endpoint still uses g.
* Otherwise status zero and count minus one nonzero gives two
  Resume witnesses. Done.debit and the equal initial count give
  equal new counts. Done.pad and the equal drawn, screen and
  old padding give equal new padding. Thus Held.move applies.
  Resume.pc and pass give equal PCs, and Resume.pos with Held's
  position equations gives equal words at 0x2008.
* Otherwise both return Back with zero, including veto, exhaustion
  and the stop response. retryOfBack gives the two owner cuts
  of cost 49. The left preserved fields come from its own frame.

The credit proof needs no equality of running times. On each side
Ready.reserve gives at least 12265, enough for goodTotal. The
remaining allowance 84845 covers the terminal cut costs as in
OfferAgreement.step. On resume slots falls by one. A nondraw
costs at most 138 and preserves padding. A draw with status zero
must fail the screen and increase padding by one while staying
below 14, releasing another 12127. Thus the debit of
138*slots + 12127*(14−pad) pays the actual time independently
on each side. Prepend the two paths to the recursive budget with
the left preservation fields. This proves the mixed offer rule
without comparing a single hash value at a nonpublic request
outside the cache.
