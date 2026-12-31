# Eligibility before cache installation

This supplies the ordinary predicate and its transfer in 2.1.6.
Use W22's Scheduled from NonceBuilder2752 and the projections checked
in AuditReaderScheduled2752. Definitions refer to 76e3ec6df.
The interface to the upper comparison remains conditional on 5.7.2.
The DirectGate.Fixed fields require W22's direct input construction
and the corresponding Room proof. No conditional probability
argument follows from this pointwise comparison.

## Definition

Let H be ordinaryHash t, r the raw projection, S the ordinary seed
field of rows t. Write p for the unchanged place. Define

    def PublicAt (p : P) (q : Query) : Prop :=
      DirectGate.Direct q ∧ ∀ z : P, z ≠ p → Away z q

    def Eligible (r : RawTable) (S : Loc → BitVec 256)
        (H : Hash) (p : P) (x : Paid) : Prop :=
      x.p = p ∧
      TopReplay.CoeffAt x.sk r x.h ∧ Scheduled r H x.h ∧
      (∀ l : Loc, l.1 = widen (packed p) →
        U (sampled x.sk x.h) x.h l = U S H l) ∧
      ∀ q, PublicAt p q → x.h q = H q

Here U, sampled and Scheduled are taken in the namespaces of the
nonce papers. The condition on U includes the entire deep array
at p, not just the two sites used by the first quarter. No query
of the chosen menu is made to define E. A Shot supplies a real
successful payment, hence an upper prefix and its actual carry.
The intended upper lemma compares any two such prefixes via
CoeffAt, Scheduled and PublicAt for the upper nonchain calls.
One must prove each required nonchain call belongs to PublicAt.
In particular a Direct query charged to another leaf is excluded.
The definition does not postulate uniqueness of the upper carry.

## An actual trial qualifies

Let K be the trial key and T its installed answer function. Assume

1. CoeffAt K r T and Scheduled r H T,
2. Attached d S H K G, Keeps G D T and Bank.book ⊆ D,
3. DirectGate.Fixed d.

Then every x with x.sk = K, x.h = T and x.p = p qualifies.
For U retain the intermediate equation of actualZeros. Before the
last projection, seed_congr with readSeed identifies the genuine
branch, and labels_eq with readDeep identifies the nonseed branch
for all deep cells. After rewriting the attachment's quarter field
this is U (sampled K T) T = U S H. Apply congrFun at l. The final
field follows from DirectGate.read with the first conjunct of
PublicAt. For installed population trials use installedCoeff,
attachedExpanded and lastKeeps. The proof of Scheduled from the
packet projection in AuditReaderScheduled also applies directly
to the compiled grant rows. It uses only the packet identity,
attachment and keeps. For returnSource trials instead project
CoeffAt, attachment and keeps from Fits, and use that audit at
the fixed member. In either case Fixed must hold on the attached
menu. The grant, cache and signing updates preserve a previously
fixed and recorded direct query because recorded is only enlarged
by extraRecorded, fixed is only enlarged by scan and compiled,
and none of the other displayed updates clears either bit.

In particular at an inactive AtPlace take x,v,t from atPlaceOffer
and retain its key/hash/place equalities. This proves the eligibility
part of the first premise of ReaderPhysicalMigration. The full
inactiveVector equality still comes from RecordsLeaf. The argument
for qualification did not require inactivity.

## Changing the message query

The same conclusion holds for a payment with key K and hash
firstHash K m T a. Check the changed address separately for each
field, since Keeps is given only at T.

* The only changed address is index (tailEntry K m) T 0. Apply
  nonce_index with tailLoaded, top = 2^25 and n = 2^25 − 1.
  It is msg of the displayed nonce and m. By classify_msg it is
  framed, hence outside G2752 by inG. Every coefficient request
  belongs to G2752 by UpperWalk.Allowed.commonCell, right summand.
  Every classified Scheduled request belongs by UpperWalk.step.
  Apply reveal_other to retain these answers. The list defining
  Scheduled uses r,H and so has not changed.
* localLabels with D = Bank.book applies at p between firstHash
  and T. Use firstHash_off on the first conjunct of permission.
  Compose with the preceding deep equation. This proves equality
  even at the genuine seed cells.
* For PublicAt use Physical.word_zero to identify the low byte
  of unpackWord q.2 0 as 4 or 0 by Direct. Either contradicts
  equality of that word to 3. Apply firstHash_off and then
  DirectGate.read. This includes offers that fail. In particular
  on two normalized trials over the same member the Direct answers
  agree by transitivity through H, even without the Away clause.

Thus for two first trials over one source the row comparison of
ReaderPhysicalRows applies before either success, as soon as
their launches and cuts exist. For every i use the two U
equations at (widen (packed p), row 2, site i%2049, degree 0).
The two high bounds follow by limbsSmall. This supplies the
mixed initial labels for the two-hash induction, not its later
menu transitions.

## Transport across ordinary members

Suppose the second member has r',S',H',K',T'. Assume the same
three conditions there, r = r', K = K', and

    ∀ q ∈ D, Away z q → T q = T' q

for z ≠ p. These are the raw and secret equalities from the base
fields and keyAt, and the answer hypothesis of LiveData.control.
Then for every x,

    Eligible r S H p x ↔ Eligible r' S' H' p x.

The proof compares **ordinary** data through the installed trials.
It requires no prior equality of the two selected caches.

For the scheduled part write L(A) = queryList (mixed r A)
(allTrees 0). For q ∈ L(H), expand mix. The unclassified branch
uses the same rawRef r at H and T. In the classified branch
Scheduled gives T q = H q. Hence UpperWalk.onList gives
L(H) = L(T). Similarly L(H') = L(T'). By UpperWalk.mixEq with
reference rawRef r, the two installed mixed functions are equal.
Indeed a classified query belongs to the bank and has row none
by UpperWalk.step, bank and hG. Thus all four lists agree.
For a classified q on the common list,

    H q = T q = T' q = H' q.

The outside equalities use the two Scheduled proofs and the middle
uses the same bank and away facts. Consequently any payment
satisfying Scheduled r H satisfies Scheduled r H' at its unchanged
hash. Its CoeffAt premise is unchanged because the raw table is.
In particular it would be incorrect to assert equality of the
ordinary answers at *all* classified packets from this proof.

For l at p, use the actual-trial U equation on both sides and
localLabels at the common installed key. Its LocalReads hypothesis
follows because permitted (.leaf p) at a query with row some
(.leaf z) forces z = p by injectivity, impossible. Hence

    U S H l = U (sampled K T) T l
            = U (sampled K' T') T' l = U S' H' l.

This proves the deep clause for the original witness through the
second member. Finally PublicAt gives Away z q and bank membership
by Bank.included on Direct's block count. Apply DirectGate.read
twice with the installed equality between them. Thus H q = H' q
at every required direct query. All arguments reverse by symmetry.

## Outstanding interfaces

The remaining upper statement for eligible successes must use
only the scheduled and raw coefficient equations and the public
nonchain queries at p. The remaining owner statement must use the
mixed first labels, those public answers and the common present
projected coordinates. These requirements still have to be checked
on the actual two executions. Neither follows from eligibility
alone. In particular the equality of the installed keys in the
transport proof does not assert equality of the keys of x and a
different successful witness.
