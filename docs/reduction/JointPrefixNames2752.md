# Fixed token names across all live extensions (prefix)

Take a finite set P of token positions and a fixed key function
key : token → Λ ⊕ ι. A left key denotes the initial label, a
right key an occurrence in U strictly earlier in rank than y.
Evaluate with Sum.elim id f and form E f as the image of P.

For any g agreeing with f on the strict prefix, each token name
is identical by cases on its key. Thus E f = E g. To obtain
d ≤ (E f).card it suffices that d ≤ P.card and evaluation is
injective on P at one live extension. To obtain avoidance it
suffices that the label of y differs from each evaluated name
at every live extension of f. No injectivity premise is needed
on a dead prefix. Specialize g to D.labs c z for Seeded.hit.

For a birth key r at a later slot t > j, it suffices that the
birth has no slot and its date is below 4*(t/4)+4, by blockLt.
For the ordinary current-center case replace this bound by the
contact date and use birthLt. Earlier tied extras and markers
are covered by stableLt with the smaller occurrence index.

For extra requests with date s in [a,a+3] split the keys into
centers at a and earlier extras in [a,s]. A center cannot
supply any extra by Ordinary.excludes. An earlier extra at r<s
is centered at r+1 and therefore excluded from s. Two extras
at different dates are distinct by this same argument, and
ties are distinct by construction. This gives size c+l and
avoidance for the union. These are local statements at actual
extensions, transported to the prefix by the preceding image
identity.
