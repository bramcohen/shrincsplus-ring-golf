# Free sites from a single exit block and one witness per label

This supplies the record and transition part of Histories.seededSite
(Uniform2752InteriorParamSweep at 5efba78c4). It avoids a simultaneous
choice of last exits compatible with every completion. It also avoids
assuming that the very first contact with a label has no exit cost.

## Target and local hypotheses

Fix a free site y, configuration c, sweep rank r and prefix f in
Histories.sweep. Write a ∼ f for
`agrees (M.U I c) r y f (D.labs c a)` on a : D.Ext c, and set

    l(a) = D.labs c a y
    p(a) = D.base a.val.1 y
    h = Fresh.rate J.u owner s z / 2048
    b₀ = max h (1/2048)
    i* = Fresh.exitBlock s

Use the parameters of seededSite, with Λ = Fin q. Keep its width,
hs, guard, hj, hu, live, hw, hz, enough and bill hypotheses. Replace
blocks, limit, main, sep, record, lag, l₀, only, near and hit by the
following inputs.

1. For a ∼ f, l(a) ∉ E.
2. There is a finite set T of ordinary divergence tokens with
   card T ≤ J.e + Bands.extra k i*, and a map L : T → Λ.
   Also fix a label l₀, arbitrary if no separate exit is used.
3. For each a ∼ f with b₀ < p(a), there are x,t with

       p(a) ≤ Fresh.exitCost x t s z / 2048
       reaches x (s−(t+1)) z → (if g then 9 else 10) ≤ s−(t+1)

   and either l(a) ∈ Set.range L or l(a)=l₀ and t=J.j+i+1
   for some i≤5 with i≤1 when triple is true.

The conclusion is `Nonempty (D.Local b c r y f)`. T, L and l₀ are
fixed for the prefix. There is no requirement to fix them across
different prefixes. In particular a separate-exit label does not
need to be known at a prefix where its charge never exceeds b₀.

## Proof

For each label l form the subset of D.W consisting of histories
a.val.1 for which a ∼ f, l(a)=l and b₀ < p(a). This is a Finset
by filtering D.W with the existential predicate. No Fintype Ω or
Fintype (D.Ext c) is required. If empty choose both exit options
none. Otherwise maximize D.base (·) y on this set by
Finset.exists_max_image, recover one extension witnessing membership,
and take x,t from input 3 for just that extension. Put some (x,t)
in the indicated option, main or sep, and none in the other. Let
both options ignore their second argument of type Option ι.

For any agreeing extension with this label the base either costs
at most b₀, giving one of the first two disjuncts of Fresh.Priced,
or is at most the selected maximum, giving the third disjunct.
Input 1 gives the remaining part of hit. The only and near fields
follow by construction, rewriting t+1 as J.j+i+2. The chosen
ordinary exit also has the required lag. Its cost exceeds one in
exit units, so Fresh.cost_support gives exitsAt and Fresh.same_block
gives t/4=i*.val.

Put the image of T under L in blocks i* and the empty set elsewhere.
Image cardinality and input 2 imply limit by Bands.adjusted_le.
The block identity just proved gives record. Histories.seededSite
now gives the conclusion, with exactly the original bill. The options
are price witnesses. They do not change the recorded predecessor at
any charged head.

## Realization for the token histories

In [InteriorHistory](InteriorHistory2752.md) §1 the divergence turns
of tokens are fixed before summing helper assignments. Take T to be
all tokens exiting in i*. Its cardinality is bounded by the selected
band because any one completion realizes the token counts. Choose
one completion extending f and read L from it. For a high ordinary
exit in any other completion, cost_support and same_block force the
same block, hence its token is in T. Its label is an initial label
or the label at a contact prescribing the token. That contact is at
or before t, with t≤s−10. Even moving a contact to the end of its
four-date block cannot move it past y. Its label is therefore fixed
by agrees. The separate non-arriving near marker, if used at high
cost, is likewise earlier, and its label is common by the same
argument. There is at most one such marker. This proves the uniform
choice of L and l₀ provided the token identifiers, prescribing sites
and near role are fixed by the slice and configuration. They must be
checked there, including the distinction between divergence tokens
and the immediate separate exit.

The remaining physical inputs are the exclusion proof, the token
identification just specified, and the per-completion lag and
transition bounds. In particular this does not infer small cost
from a missing previous contact. At width 16 and q=4, the example
in InteriorSeeded2752 at date 11 has initial divergence at turn
zero, cost 2 exceeding 16/15, and no previous contact. It uses
a token in block zero here. The construction adds zero ticks.
Allow 6–12 kB for the abstract selection lemma excluding the
physical inputs.
