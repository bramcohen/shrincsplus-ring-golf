# The real service history supplies the winning Machine

Use the same signature type in both trees and the identity decoder.
For a raw tree t put e(t) = (Raw.eval h pg sk t).2.2 and
c(t) = (Raw.eval h pg sk t).2.1. For histories x and y let Preserves
mean x is a subset of y and every issue in y occurs in x. This
relation is transitive, preserved by cons on both sides, and holds
between x and any extension of x by a read at the head. It also
holds between x and its reversal.

Prove by induction on d that e(reads j t d) preserves e(t) and
has length d + length e(t). Prove unpack id t = t by structural
induction. For each issue m v in e(t) assume B+1 ≤ calls h
(pg.sign (sk,m)). Then

```lean
Preserves (e t) (e (pad j B t)) ∧ (e (pad j B t)).length ≤ c t
```

Induct on t. The leaf gives the empty list. An ask adds a read and
one unit of cost. A sign uses the very same evaluated reply on both
sides. First cons that issue onto the induction result. Then apply
the reads lemma and transitivity. The sign charge covers the B new
reads and the one issue. In both cases restrict the assumption to
the tail by cons membership.

Take t = compile pg adv tp pk and C = reads j (unpack id (pad j B t)) d.
If t wins and d + c(t) ≤ N, walk_done at C identifies the real
history with reverse e(C). The composite Preserves supplies both
premises of won_compile. Equality of the real and public runs at N
transports that Machine to the public history.

For an original win at cost at most Q use under_exact at keygen
floor 3 and sign floor 1, then compile_eq at underCap adv (Q-2).
This supplies the win and c(t) + keygen cost ≤ Q. It suffices that
d + Q ≤ keygen cost + N. In particular d = 4 and B = 3115008
give priced. The sign floor B+1 is required only on reached issues.
A global sign floor of 1 alone would not cover padding.
