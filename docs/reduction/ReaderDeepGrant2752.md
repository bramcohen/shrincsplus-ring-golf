# R.12.2 and R.13.3 — an issued-key catalog local in the deep labels

Paper continuation of #676, #684 and #687. Indices and numerical
constants measured from f490388a8905af3ce8f8badea8637b0502dc5871.
Identities below are exact. Use the pinned data with the following
profile at p = (a,b,c,d):

    k(p) = [b.val ≥ 960] + [d.val ≥ 312] : Fin 3.

Take the cap at each deep row j to be (Bottom.cap j).val, with
the ordinary extension at other indices as needed. The level-one
grants below do not depend on cap. Keep the common raw policy and
fixed owner replies. Do the following catalog construction before
making the draw in #684.

## Which labels a ticket grants

Suppose the second part of an issued key q is a good digest z
(convert Fin to BitVec), with accepted subtype A. Write (p,t)
for Draw2754P.read point2752 z.toFin. Then the 45 low locations
used by lowSlot in NonceLowSaved are all granted at depth one
when the ticket set at p contains t. Count one location for
index 1 and the 44 indices 4 through 47 inclusive. The position
is widen (packed p). Explicitly these are

    (45, active A 45, Forward.value A 46 + 13)
    (j, other A j, Forward.value A j)     for 2 ≤ j ≤ 45.

Here are the coordinate checks needed for this claim.

* Payment.layout_eq gives p. For the route and ranks compare
  Uniform2752DigestLayout with Uniform2754DrawPLayout at the same
  accepted word. The first layout's parse restricts the combined
  carry and changes its bound. Both lo and topPart use identical
  takeLow products in Alias29Layout and DrawPLayout. The route
  is the unchanged r and both rank fields use ranks.symm on
  (u,v,s,t',z') in the tuple patterns of arrange and permute.
  Both ranks maps split at 255,255,p₀,p₀ with last factor 255,
  where p₀ is the limb modulus. The h,j interchange at the end
  is outside these fields. Thus RingDigits.routeOf A = t.1 and
  rankOf A = t.2, by product and Fin extensionality.
* Forward.depth A = 4 + k(p).val by Alias29FieldMeta.height.
  Event.width is 16 times two to that profile. Hence Event.owner
  has value Forward.seed A. Event.turn is direction = 1 and
  direction is zero or one. Induct in j using Alias29Population.step
  and VerifierForwardColumns.column. Both update the site by twice
  the old site plus the direction modulo 2049. Thus Event.path's
  site j has value column at j. Stepping in the opposite direction
  gives sibling at j, i.e. other A j. Site 46 is active A 45.
* For j < 44 the j-th Forward.value equals Event.digits t j.
  Unfold Alphabet.decode on both sides by Paths.splitRanks =
  decode.trans vector. Use Paths.ordinaryAt with j/4, then cases
  on the eleven possible indices: the symbol lookups are top,
  second, middle for 2 through 7 and last for 8 through 10,
  at nibble j%4. For j = 44,45,46 use PhysicalRanks.correctWord
  in Alias29GuardTable at the final Fin 255 component of splitRanks.
  Its three equalities give the two nibbles and the quotient by
  256, respectively the a,b,c fields of Event.last. This step
  uses the guard table identity rather than just equinumerosity.

Take the subtype witness for t. The mate and leaf disjuncts of
ReaderGrantClosure2752.Grant at n+1 with n = 0 now give the claims
by mateDeg and leafDeg. If the dependent bounds in degreeNode
or stageNode fail, the returned node is constant anyway. Grants
persist when adding tickets: transport each subtype witness along
inclusion and induct on n, retaining both premises of a join.
In particular the witness may be an issue at any earlier position.

## Enlarge the catalog separately at each key

At refined tag b and good q form an index containing

1. q, the raw table, coins and fibre selector,
2. the canonical spliced table X restricted to **nondeep** queries,
3. the U labels at the displayed low locations for q.

For the last item compute U with the tag seed and X. This agrees
with ordinary U by labels_eq since #680 and splicing fix every
deep packet. Out-of-range entries can use a fixed default.
There is no full seed or deep table in the index. Keep the full
tag everywhere else, including the desk. For a bad key set the
entry to none. A Reached key is good by producePaid, At and the
receipt's accepted digest.

Use the union of Reached entries of #677 over **all** represented
members with this index, choosing one row if inhabited. In
particular this may fill a formerly absent entry. The index depends
on q but not the desk message or history. It defines a table at
each tag and is independent of the subsequent draw by the same
issuedSource erasure as #684.

To justify this union, repeat the cross-source proof of #676.
The required changes are as follows.

* Equality on nondeep canonical spliced queries implies equality
  of ordinary hashes off deep, quarters and messages by inverse
  classified locality in #687, byte separation and the off-quarter
  rule. Hence mixed, the scan pair and all Direct reads agree.
  The upper part of #676 still uses the same raw and may use the
  left ordinary hash as common reference: the right Scheduled
  proof changes reference by equality of mixed and agreement on
  classified queries.
* At each place the two ordered focused hashes agree on **every**
  query. In NonceFocusedInput.focused the canonical tuple branch
  returns the ordinary reply at its own deep zeros. This equals
  the canonical value at zero by phiShift_at_zero and #680, hence
  is shared. On publicAt and lowAt the ordinary hash is shared.
  Else both return zero. The two ordinaryVector values now agree
  by focusedVector. The start and higher predicate agree by
  offerCarryOf_congr and eligiblePaid_iff_of_schedule. Thus
  orderedTable agrees, including the checks using these vectors.
  Apply the same two individual focused comparisons as in #676.
  Neither equality of the original zeros nor a common seed is
  needed.
* For Receipt.At.lowWords use lowSaved and allLabels separately,
  then same.place and same.accepted. Expand lowSlot, degreeNode
  and stageNode. Equality of the corresponding label in item 3
  above gives the node equality whenever the bounds hold. In
  the other branches use reflexivity. Apply the three projections
  as before. The rest of the assembly in #676 uses these low
  equalities, the common upper and owner data and Direct reads.

Thus any two witnesses give the same packed bytes. The table
still packs correctly on each Reached key, and is still common
at equal full tags. All uses in #684 therefore go through with
this larger union. In particular the comparison needs no transport
of the existence of a Reached witness when a deep label changes.

## Locality at an issue

Vary the coordinate a(μ) of #687. The nondeep canonical spliced
table is fixed. If an ordinary opening at message m is some q,
both copies have this same opening by #678 and #687. If μ is
outside the displayed locations for q, the index agrees and
the two payloads are identical. If μ is inside, **either** copy
returning some signature grants μ after the issue: the wire salt
is q.1 by its chosen witness, and the actual message word is
q.2 by the opening on this copy. Apply the ticket calculation
above. To handle absence, use one more choice. First
look for a row with the full index above. If absent, look for one
with just items 1 and 2, still including q. Return none only if
both searches fail. This fallback is identical at identical full
indices. Its row still packs successfully at q with wire salt q.1
by its own witness. It is never used on a Reached key of the
member in question. Existence of a packed reply now depends only
on items 1 and 2, so it agrees across the variation even if μ is
inside the displayed locations. In that case both copies grant μ
or both payloads are absent.

Consequently along a path where μ is still unavailable after
the issue the replies agree, since a successful issue involving
μ would have made it available. This is the sign step needed for
the prefix premise of #687. It is important to use this completed
table consistently, including for the ordinary paths: no equality
with old paths after a fallback is claimed. The remaining read
comparison, other hit estimates and Lean integration are open.
