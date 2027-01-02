# C2 — terminal core and release alarm under response replay

Source audit at b3a4551ff4 for TransportBottomDriverTrace, Projection,
Segment, Observe and RecoveredStates, a26965a5ae for ReaderBill,
ReaderTicket, ReaderReplay and ReaderReleaseTrace2752. Exact indices
from the definitions. No numerical error term.

## Remove the choice of idle slot

In gameAt unfold z (some b). By slots this is always (P b).slot
with the same programs, adversary and horizon. The b₀ argument only
appears in the none branch. Thus at a tagged copy the game, observation,
service, terminalCore and marked predicate are independent of b₀.
For a witness slot take b itself. This reduces the universal in #613
to a single test. It does not identify two different positive tags.

## Prove the terminal equality before clearing otherBad

For a channel c put p = c.responding frame T (opening d r T).
For raw tree t, history es, availability rel and fuel L with
t.Safe L, start track at state ((t,es),rel) and core
historyCore d r T es. Its first output at horizon n is exactly
historyCore d r T applied to the history of

    (advance x p)^[n] ((t,es),rel).

Induct on n generalizing the state and fuel. Zero is reflexive.
For successor use track_step and iterate_succ_apply. Done is fixed
by advance (the merge with false preserves rel) and returns the old
core. At an ask use the cached answer with the selected fallback
as in observed. Split frame. A framed ask executes askHash even
on a cache hit and appends the corresponding read in reverse order.
An unframed ask leaves the core alone. The increment in tickAsk is
to the second projection only. Both are precisely update on the new
event, and safe supplies safety of the selected continuation. At a
sign, zero fuel contradicts safe. At successor fuel use the merged
availability, payload at opening d r T m and askSign, then apply
the induction hypothesis with decremented fuel. This proves the
claim without recovering the full history from a terminal core.

Now use Channel.projects at emptyCore with tinv_empty and the
service tag's safety at 2^40. The empty-history instance identifies
ServiceTag.terminalCore with the preceding fold. Use the run/iterate
identity from states_eq, including the final time rather than just
the observed Fin indices. Separately ServiceTag.replay gives the
launch snapshots on cleanCore needed for billing.

## Specialize to the desk

Take d = config g and r,T from gridObs. Panel.specializes and
Specializes.synchronize at i = Q - 6 give the final encoded session
after 4+i = Q-2 steps. Its history is es.map (record o) ++ pref,
where es is the resolved ordinary desk history. The four initial
padding reads act identically on the core by padding_unframed.
Induct on es from the tail. A recorded read has unchanged query.
A recorded issue has unchanged message. update ignores both reply
fields, hence

    terminalCore = historyCore (config g) r T es.

For identification with the installed history, #610 suffices on
the common tree with the matched selector and tape of #608. Even
equality of just the event list projected to issue messages and
framed read pairs suffices for this last core identity. Unframed
reads may be deleted and arbitrary answer fields erased. This
weaker projection alone would not prove fee comparison.

## Use at the release boundary

Choose g,r,T above in Installed. Under the history identification,
Installed.alarm into η = terminal signal is the identity after
rewriting. Prefer defining η only for usable tagged copies, false
otherwise. h_usable_tag ensures that every machine case is tagged.
The signal disjunct of marked proves h_suffix_hit and h_η_off follows
by construction. Equivalently for the least event of #613, any
machine data with the other Installed fields at this g,r,T makes a
nonsignaling copy Quiet. This argument does not transfer arbitrary
signals between games.

Open are P/W across actual copies, the matched tree and selector
inputs, and construction of the remaining release data at that same
posterior table. In particular Installed.present and SameOpening
cannot be inferred from terminal equality. No unconditional C2 claim.
