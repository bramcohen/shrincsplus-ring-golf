# R.12.5 — the least required mark set

Measured field signatures at a26965a5ae in ReaderInstalledSuffixBill2752,
ReaderVerifierRelease2752 and Uniform2752ReaderBill. This is an
exact logical reduction for a fixed source, L_ev and projection.
Assume h_usable_tag. The machine and desk games need not yet agree.

For each usable exterior u and half pair let Pre be the conjunction
of the first five premises in h_machine, ending at ¬(w.I ∨ L_ev).
Let Quiet be its entire existential conclusion with False substituted
for the argument E of Installed. In particular allow all the original
choices of xs, y, message, key, decode, need, log, game, starts and
digest table. Quiet requires the negation of Stopped.signal on the
chosen historyCore by Installed.alarm. Define on the full grid

    Required i := ∃ hu : S.B.usable i.1, Pre(i,hu) ∧ ¬ Quiet(i,hu).

The dependence on hu is proof irrelevant. This definition contains
neither a desk bid nor η.

## Eliminate η exactly

For every η, h_machine is equivalent to Required ⊆ η.

* If Required holds and η fails, h_machine supplies all witnesses.
  Replace the alarm field by composing the supplied alarm with
  ¬η. All other fields are unchanged. This gives Quiet, impossible.
* Given inclusion, Pre and ¬η imply Quiet by classical contradiction.
  Use its witnesses, replacing the alarm by False.elim after the
  Quiet alarm. This gives the required Installed at E = η.

Equivalently use propext (iff_false_intro h) at a proof h of ¬η.
In particular Required itself satisfies h_machine and h_η_off,
the latter by h_usable_tag. Thus existence of η satisfying those
fields and h_suffix_hit is equivalent to

    for every i with Required i and gridTag i = some b,
    for every initial slot b₀, marked at b₀,b,gridObs i.

This is both necessary by inclusion and sufficient by choosing
Required. No need to mark arbitrary unusable copies. Conversely
an arbitrary oversized η cannot be justified by this equivalence.

## Desk comparison

For the actual suffix condition take terminalCore before clearing
otherBad for the signal and cleanCore for the suffix targets.
For fixed b and b₀ the entire right hand side factors through gridObs.
Therefore take the existential image of Required along (gridTag,
gridObs), dropping halves, spare and replacement coordinates only
after the existential projection. One forcing copy suffices to
require that observation at every initial slot. Check signal there.
If it fails, require one affordable free occurrence with tape word
in its priced target, as in #597 and #602. This is the exact clause
family for the least η. The empty target option works iff every
forced observation has terminal signal.

For a sufficient signal-only construction, on Pre supply all fields
of Quiet except alarm, with the implication from signal at the
chosen historyCore to terminal signal at every corresponding slot.
Whenever any such slot lacks signal this supplies Quiet, so Required
forces signal at all slots. In the other direction a sufficient
obstruction is Pre with no possible Machine (or every compatible
installation signaling), a slot with no terminal signal and no
free suffix ask. No targets can help there. A single signaling
choice of game or machine alone does not establish Required.

This removes an existential event from the interface. Producing the
actual release witnesses or proving the resulting forced observations
covered remains open. No unconditional mark claim.
