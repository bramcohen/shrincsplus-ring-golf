# Locality of an issued catalog witness

This audit addresses 8.2.5, 8.2.5.3 and 8.2.5.4, including the
projection at 8.2.5.4.2. Sources are ReaderLookupSupport2752 §§6,
8 and 11 on bramcohen/astra-w21-measure at 122f4b7af, with the
ReaderInstalled files below at that same revision.

## The catalog can change off the chosen traces

Fix one trial, message and catalog. For each output and terminal
state satisfying the evaluation, kept, arrival, halt and buffer premises of ReaderInstalledOutput2752
OutputRows choose a single witness from §8 OnIssued. Put just
its pair (x.p, ticket x) in a set K. K can be defined by ranging
over a chosen witness function on the subtype of valid inputs.
No decidability of membership and no finiteness of machine states
is needed. If there are no valid inputs take K empty.

Use the namespace Routed with the opens of ReaderInstalledCatalog2752,
the §8 definition of OnIssued and its additional A5 opens. The
witness domain can include proofs of all premises. The following
form avoids naming the choice function in the conclusion.

```lean
theorem issued_locality {w : Trial Empty} {m : Message}
    {pair : Node × Node} {U₀ : Loc → Lab} {get : Catalog}
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (hit : OnIssued w m get) :
    ∃ K : Set (Uniform2752.Digest.Place × TicketRow.Key),
      (∀ p k, (p,k) ∈ K → w.kept p ∧ (∃ q, get p k = some q) ∧
        ∃ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
          w.kept (w.place m z) ∧ issuedKey w m z = k) ∧
      ∀ get' : Catalog, (∀ p k, (p,k) ∈ K → get' p k = get p k) →
        OutputRows w (table pair w.kept (assemble U₀ (supply get'))) m
```

For membership eliminate the witness in the image defining K.
Use its live proof, lookup, original output with evaluation and
kept proofs, and the issued key equation for the first conjunct. For the second, fix the
output z, evaluation, kept proof, T, arrival, halt and buffer
equation. Use the chosen witness for this input. Rewrite its
lookup by agreement at the pair in K. All its other fields are
independent of get. In particular the same q and r suffice.
For a choice-free proof one may enlarge K to all pairs reached
by some such witness. Neither proof needs agreement off K.
The construction allows a different witness for a different input,
but the catalog in the conclusion is fixed before those inputs.

## From a single receipt to the visit

ReaderInstalledPieces2752 defines Matches with precisely eight
fields. For the **same** retained r and pieces q give the half and
quarter sibling records, owner-offer answer, all bank values at
the chosen cuts, the ring word at quarter + 48, all nonces, all
decoded tip labels and every sibling path. The equations must use
the actual tip and state. Matching only a selected path index
would leave the other indices open. Matches.project now gives a
part, success of q.parts, equality part.upper = q.upper and
alignment of the values. Rewriting the bind in supply by the
chosen lookup gives the entry for get'. This proves the step at
8.2.5.4.2 conditional on the eight numeric projections.

Continue at agree.project in outputOfCatalog. Rewrite g by the
hash and key equations and transport the per-layer AlignedUpper
proof by the equality of upper records. Apply assemble_hit with
the chosen return, retained record, head and log. Rewrite x.top
by the same key and hash equations. Injectivity of some applied
to the two scan equations gives pair = x.roots. Substitute this
and the issued key equation in the Visit goal. In the order of
that constructor use the routed row from live and found, the same
head, Front, Launch, Held and root words, arrival at T, the input
halt proof, arrival at i, sources from the aligned record and the
returned link. In particular halt already has type Issued.Halt im T.
There is no additional stop premise. Taking get' equal to get proves
the §8 consequence for 8.2.5. A single witness cannot prove Placed,
whose retained record is universally quantified.

## Labels at the same member

For 8.2.5.3 use genuineAt in §6. Fix the inverse member after
eligibility transport before choosing columns. ReaderInstalledGenuine2752
genuine takes attachment, preservation and coverage, in that order.
The first is attachedExpanded on the prepared compiled rows at the
chosen columns. Its seed and background are the projections of that
member. The second is lastKeeps for those columns. For any deep
cell, Bank.included at block zero followed by the book inclusion
proves coverage. The conclusion therefore uses the common seed and
background but the actual final oracle and key of the columns.
It needs no scan premise.

These checks leave the construction of the normalized lookup and
the actual per-layer selected and cells witnesses at 8.2.5.4.1
and 8.2.5.4.3 as separate obligations. No catalog is synthesized
from the trial to satisfy a prior-uniformity requirement.
