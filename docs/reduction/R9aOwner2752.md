# R9a owner presence and the domain of paid visits

Work in SignerLog.Reader.Replay. Write T for SignerLog.Scan.TargetStages.
All results below are at a single installed hash h. In particular the h
used for the upper outcomes is also the one used for launch. The isolated
owner evaluates on InstalledRows.mask p h.

## Scope of the claim

For the actual T.S the values r3, r2, r1 at p are definitionally independent
of salt and digest. This follows by unfolding AddressStages.S and the three
r definitions in order. It includes the carry into s0. T.replay sk m s cover
already proves ReplayFacts for the genuine visits with T.C and T.R. A domain
exists by T.enlarge ∅. ReplayFacts makes no s0 comparison.

There are two separate gaps in deriving Owner from A5r alone.

* Owner quantifies over every digest at p, even if it would be rejected
  before payment. The all-ones digest has second limb 2^50−1, whose quotient
  by 39·135·255^3 is 12896. It fails good, for every mark. A5r's OwnerRows
  and legal_owner both use a successful pick. Even on legal picks, the free
  ranks and route in Digest.Choice vary at fixed p. No equality of decoded
  digits follows from equality of p.
* OwnerAt supplies a one-sided loss implication for a particular ticket
  under Good and no overflow. It neither identifies the loaded arguments
  between two tickets nor inverts an arbitrary success into a winning
  first pass. A minimal abstract counterexample to inference from ReplayFacts
  and positive takes constant successful tree stages (zero carry), empty
  query sets, and a pure owner returning some () exactly on digest zero.
  At one retained place digest zero succeeds and one fails. All location
  obligations are trivial for pure computations. This is a countermodel
  to the implication, not a claim about execution of the signer.

## The precise retained record sufficient on the image

Fix p. Keep Passed (T.S sk m 0 0) h p and a winning owner record. One
sufficient record consists of a carry c and candidate list xs with

    lost (strictHit c) (matchOffer c) (response p (mask p h)) xs 14 = false

and, for each ticket (sa,a) in scope, the actual

    ReadyOrder (mask p h) c (response p (mask p h)) xs
      (ownerStart (evalWithAnswerFn h (launch sk m)) sa a p
        ((T.S sk m sa a).r1 h p).2.2).

Only the prefix through selection matters. It suffices even to supply
different lists per ticket with that win. A none at r0 would be localFailure
0 with reference h, so prepared_loss gives true for the same lost test.
Thus the owner is present. With all tickets in scope this proves the
literal Owner and positive (take ticket zero). For a successful upper
record at any other ticket use definitional independence. Positive follows
by T.compose and Stages.compose_eval, reducing each flag and then r0.

The missing machine input is the transfer of a retained winning search
to ReadyOrder at each paid ticket. A common winning list needs the same
loaded endpoint values and owner carry, the same examined responses after
installation, and the physical ordered-prefix invariant including the veto
and typed-return checks and the step budget. The zero and size fields refer
to the initial pad and slots. A5r does not establish that these are the
retained record's parameters. A terminal execution witness may alternatively
supply a typed prefix with 84845 steps reserved. The three successful upper
flags must also be connected to the installed records. Neither transfer
is implied just by calling a place retained.

## Exact exclusion on the paid domain

For the paid variant require the displayed record only when pick mark a =
some p. For every p construct a legitimate fallback digest. Choose the
packet with place p, all five choices zero (including both route fields).
Its multiplicity is one of 745, 820, 828. Apply layout.symm to this packet
and its mark. The accepted subtype supplies good, and layout.apply_symm_apply
gives pick = some p. Let repair mark a p return a when picked at p and this
fallback otherwise.

In the address stage program replace only the owner argument a by repair
mark a p, keeping sa. This agrees exactly at every paid visit. Its Regions
proof is unchanged since it mentions only the upper stages. AddressStages.replay
therefore gives ReplayFacts. Every owner invocation now uses an admissible
digest, proving Owner on this total program by the previous argument.
Positive holds even for the original program by using the fallback.

Apply Replay.plan to this total program. Its failed field contains a pick
witness at the same p as the visit, hence is equivalent pointwise to

    ∃ p, pick mark (word i) = some p ∧
      evalWithAnswerFn h (T.visit sk m (sa i) (word i) p) = Sum.inl f.

Transport excludes across this equivalence. The resulting Plan has this
exact original failed field by definition, keeps the same mark, word and
retained, and makes no assertion about success at an unpaid digest. This
transport does not require any change to the installed hash or to the
definition of a retained place.
