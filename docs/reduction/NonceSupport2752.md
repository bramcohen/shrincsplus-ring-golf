# Consumer of the physical support selector

This is the section 5 adapter to
[ReaderPhysicalSupport2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/83b7932f81c4c039ac741ec603a5b171e109925b/docs/reduction/ReaderPhysicalSupport2752.md).
The arguments below are conditional on the eligibility and physical
comparison inputs. They replace the old TraceReady route for the
changed selector.

## Bind eligibility to the offered paid record

Use E : (p : P) → Paid → Prop, fixed before installation for this
member. In the displayed statement Vectors means the original function
type. For the enriched structure in
[ReaderPhysicalMigration2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/72f888ae7714a6537a07822f0f0638208fe778b2/docs/reduction/ReaderPhysicalMigration2752.md)
instantiate E by its eligible field and L by its data projection. Let OnSupport,
success and Uses be the proposed predicates for E and L. The following
are the new binders at [atOffer](../../src/Uniform2752NonceVectorView.lean).
The constructor takes an actual eligible record. An existential
Offered and an unrelated existential eligibility assertion would lose
the needed identification.

~~~lean
def EligibleOffer (E : P → Paid → Prop) (sk : SecretKey) (h : Hash) (p : P) :=
  ∃ (x : Paid) (v t : MachineState), x.sk = sk ∧ x.h = h ∧ x.p = p ∧
    Arrived (tailEntry x.sk x.m) x.h x.t ∧ ReturnedOffer x v t ∧ E p x

theorem atEligibleOffer {E : P → Paid → Prop} {L : Vectors}
    {sk : SecretKey} {h : Hash} {p : P}
    (out : EligibleOffer E sk h p)
    (eq : vectorAt p (physicalZeros sk h p) h = L p) :
    ∃ a : Reading p, OnSupport (E p) (L p) a
~~~

Unpack out into x,v,t, the key, hash and place equations, arrival,
the returned offer and eligibility. Apply shot_iff to the place
equation and the offer ⟨v,t,returned⟩. Choose the resulting reading a
and shot. Its first support conjunct is ⟨x,eligible,shot⟩.
Rewrite a.1 and a.2.1 using shot.key and shot.hash backwards and then
the key and hash equations from out forwards. For each requested
owner, sector, degree and rank evaluate eq at those indices by
congruence. Presence is unused here because this call occurs on an
inactive completion.

A sufficient local producer is a strengthening of bankOffer with the
same proof through skips and failures, appending eligibility only at
the returned branch. Keep the actual selected bank entry, top pair
and payment witness until that branch. Discharge eligibility there
from the proposed presecret environment. Do not quantify over every
abstract Paid with a selected place. The current atPlaceOffer erases
the internal route, so an alternative is to keep the producer at
the actual call in ranksOfVector and pass EligibleOffer directly.
These routes still require physical eligibility.

## Rank extraction and absence of a dependency cycle

The result of extract stays Extracts c p (L p) for the label
projection L. Use indexDecoded at a decoded slot on the chosen
reading's filtered live ranks, with the projectedLabel equations
for each member. At an undecoded slot the list is empty. This is
the per-slot construction in the supplier note. Equality at degree
seven of a child comes from presentBranch, with its own membership
proof. Keep E outside the equality used by the final rewrite in
[ranksOfVector](../../src/Uniform2752NonceVectorRanks.lean).
At the inactive place the existing inactiveVector gives full equality
of the actual trial vector and L p. Apply atEligibleOffer, use Uses
for cache.success, then apply extract. Only after extraction rewrite
L p to the trial vector. Its type now contains neither E nor the proof
of success. The subsequent address, argument and word equations are
unchanged.

In particular choose the same witness for observe, pick and projected
labels at each fixed (E,L,p). Proof irrelevance identifies choices
made from proofs of the identical proposition. Do not rewrite a
dependent choice across two different environments.

## LiveData in place of GrantData.trace

The precise replacement target at [poolFields](../../src/Uniform2752NoncePoolFields.lean)
is LiveData on examinedInput (grantInput input) and examinedReads
(grantInput input), with base, raw and release unchanged. Keep
examinedVisits for visits and the previous fields proof for profile,
cap and raw/release/profile/cap. For control take the two usable
rows, equal base, equality away from deleted place p and a different
place r active on the left.

1. Use keyAt at both rows and equal base to identify the key.
   Use vectorAway to identify both trial vectors at r. This does
   not assert equality of both ordinary vectors at all ranks.
2. Obtain ReplayLive twice from replayAt using visits and RecordsLeaf.
   This theorem uses active visits on active rows and inactiveVector
   on the others. Neither case calls LiveData.control.
3. On an active right row, take both chosen witnesses. On common
   present ranks use OnSupport, ReplayLive, trial equality, then
   the two right equations backwards. Apply the supplied comparison
   to obtain SameControl.
4. On an inactive right row, take the left chosen witness. Its
   eligibility transports along the retained projection by the
   one-sided E implication. Its labels agree on its own support
   with the left trial by ReplayLive, hence with the right trial,
   hence with the right ordinary vector by inactiveVector. This
   proves right success using the same witness. Apply step 3 to
   the actual right choice, whose support may initially differ.
5. As both success tests are inhabited, the biconditional is true.
   The control equality for every proof of each follows by proof
   irrelevance. Pair it with the hide equality from grantTrace.hidden,
   which only needs fields, messages and memberHide. Factor this
   proof out before replacing the trace parameter.

Now [liveSource](../../src/Uniform2752NonceLiveSource.lean) gives
SourceData. Apply [vectorPopulation](../../src/Uniform2752NonceVectorCount.lean)
with the request projection, extending its ranksOfVector argument
by the inactive EligibleOffer producer. This is the same call as
the last line of grantPopulation with the new SourceData. The
aggregate inequalities and auxiliary Kc are unchanged in form.
The selected rows have changed, so their Room, joint sampling,
eligibility, reader charges and return agreements must be proved
for these rows. No property of the old chosen selector is imported.

Quantify the eligibility and control premises after choosing b and u,
at the actual scanInput of returnInput, as in the supplier migration.
In particular no equality of active populations before and after
changing the selector is needed.
