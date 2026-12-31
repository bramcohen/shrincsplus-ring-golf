# Audit of normalized start and successful trace validation

Conditional pass for ReaderNormalizedStart2752 §§1–5 (b4e60d4d9)
and NonceExitCalls2752 (a198c0b72). Here are the localization
details and a smaller induction for §4. Use these restrictions
also in ReaderPhysicalSynthetic and ReaderPhysicalIsolated.

## Start, decision and focus

The count construction can use allCounts.from_rows with the
last state unchanged. Copy by stable_allCounts on CountCell
using CountCell.bounds. Copying just the initial high range for
Menu.Parameters.of_loaded needs the independent zero degree
word. Keep the metadata writes from S, including 5184 and 5192.
AtClear uses Row2.Output u u n only after these writes. Label
identity uses x19, whereas the sibling lanes at the two strides
use zero memory. The saved target, count cells and high range
miss every metadata write. The seek counters here are 1150000
and zero. None of this exhibits an issued physical visit.

At the cut, a hit and a zero exit each supply TreeExit. Thus
exitUnique compares their lengths and states even across different
resume heights. This proves both exclusions before a one exit,
rules out a hit in the none case and excludes a one exit on a
zero return. Include dryRefused before applying this argument.

For each public singleton retain q.1 = 0, its actual shape,
permitted (.leaf p) q **and** row2752 q = some (.leaf p).
One can factor three row lemmas inside SignLogPacketClass2752,
before any private helpers go out of scope.

* For offer_permitted at i = 0 retain the goal immediately after
  applying permitted_of_some. Its proof is the existing rewrite
  with e3 and orElse_some. Reduce addr 0 p to .leaf p.
* For root_permitted and join_permitted retain c before applying
  owner_permitted. Rewrite row2752 by classify_of one h and c.
  Unfold kindRow, reduce the height alternative to none and
  eliminate offerAddr2752 by offer_of one h and the zero low
  byte. The remaining bind is respectively
  (some (w1 q % 2^48)).bind posAddr or (some (w1 q)).bind posAddr.
  Rewrite by place and apply pos_addr p in each case.

Transport each result across the packet equality **before**
using hash agreement. For the offer use the same query on the
two responses. No converse of permitted_of_some is available.
Owner.extend.on_row now applies on the public part, and the
installation at a distinct row leaves these coordinates alone.

## Birth witnesses without an evolving link predicate

Fix p, the common height, G and the zero-pair vector throughout
the mixed comparison. Write D(o,t,i) for the eight **queries**
in §3 for a legal rank i. Define a relation B(o,t,i,z) using
slots at the common height, reindexing the owner by its value.

* For t.val ≥ 2 take z equal to Snapshot.quarter o h i with
  the common size proof. This expression only uses the size.
* For t.val < 2 require k : Fin 25 with k.val = i.val and
  z = halfSlot owner ⟨t.val,h⟩ k.

The second clause is a **birth witness** for this execution.
It is stronger than an arbitrary existential in Snapshot.linked.
To produce it take the actual half table byte k at the tip.
As in ReaderPhysicalPreview, use the current counter N below
tipLimit, Entry.valid and args.off to read 0xffb400 + 2*N + side.
Use High from the physical front and SquareTable.bounded, giving
25, 17 or 15 according to height. Form i from k.val and this
bound. Both sides have that byte. The child nonces at this
operation are Width.coord k.val b by commonNonce and the initial
square table. Hence the halfRank calculation may use this very i,
and each child uses Width.fits and childSlot at that i. This
includes a warm child of a cold half. No rank is inferred from
an arbitrary pointer on the synthetic side.

For any set K of slots, let A K q mean focused public or

    ∃ o t i z, B(o,t,i,z) ∧ z ∈ K ∧ q ∈ D(o,t,i).

Strengthen right good by conjoining A K q to permitted for
each q in its **same** TracePrefix list. Call this GoodAt K.
It is monotone in K, forgets to good, and composes at fixed K
by TracePrefix.trans and membership in append. Asked.calls
and Reader.Program's queryList have identical construct terms
(Uniform2752AskedReads and Uniform2752ReaderProgram), so repeats
and order survive this step.

At a boundary with live set L strengthen just the positive
return of the paired induction. For terminal left state v put
K(v) = {z | Hot v z}. Require L ⊆ K(v) and GoodAt K(v) on the
right. Keep ordinary good on retry. This is an output predicate
depending on the endpoint, with no prophecy about v at entry.

1. For a step to a new boundary M prove L ⊆ M and GoodAt M on
   its right segment. On success of the suffix use M ⊆ K(v)
   to lift that segment and compose. On retry forget to good.
   Unchanged cache steps take M = L. A direct hit keeps every
   flag by book.cache.left and Keep.offer on Done.frame.
2. Dry segments use the empty list. Public hash steps use the
   singleton above, even on a rejected comparison. At a tip
   retain Book.tipRun's inclusions. For each cold fill group
   the whole chain through insertion. Use the singleton from
   Chain.replay with packet.input and the tail induction in
   NonceExitCalls. The degree-seven query follows by pairAddress,
   with zero operands for a quarter and the two ordered child
   endpoints for a half. For d < 7 apply unaryAddress at 6−d
   to the node given by atRankValue at d. This proves membership
   in D before applying G. Charge the list to the inserted slot
   using B above and lift through later insertions. Warm paths
   have no chain list. This requires no claim about a partial
   fill at an interrupted exit.
3. At a reached success use exitUnique on the physical prefixes
   from their common launch. Take the actual snapshot r of that
   payment. Transport K(v) membership by Returns and hot_iff
   to r.kept, reindexing at the common height. For a quarter
   this already proves present. For a half use the history
   and SquareTable.Correct from the proof of Snapshot.covered.
   Apply History.squareChildren at k. In linkedOfRecord use
   addrOf of this half as the existential pointer, replacing
   ptr by reflexivity. Its two childSlot rewrites apply since
   k.val = i.val. This proves present even for a discarded tip.
4. Use ReaderPhysicalPeer and controlOfHot to transfer present
   to the normalized snapshot. In the quarter case of matchesEq
   take the Covered witness for the parent side on r. Its first
   conjunct gives a hot half at the selected pointer, so the
   child equation is available there. The synthetic side needs
   only its flag equivalence. Thus every A K(v) witness passes
   validation and Covered transfers by the same root equations.

This version defers all link reasoning for the query check to
the physical endpoint. It does not need a history of synthetic
writes or a general theorem turning good into validation.

## Scope

The old active case needs full answers on examined queries
and then on the present dependency lists. The inactive case
uses equality on all of E(p), including the tuple supplied
through inactiveQuarter. Equality elsewhere follows from the
fixed default. In particular validation at G transfers on a
reached success even when the ordinary record was inactive.
Only after higher presence and validation may inactivity there
be reduced to failure of Nodup. Keep the first bit unguarded
for the failure implication. The upper projection, physical
bank and installation laws, mixed execution lemmas and a source
estimate for this precise focused predicate remain obligations.
