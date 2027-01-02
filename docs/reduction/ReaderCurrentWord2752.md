# R.12.2 and R.12.5 — vary the current word

Paper at f490388a8905af3ce8f8badea8637b0502dc5871. Field names and
index conventions measured from the Lean definitions below. All
counts are exact. Use the family in #671 in which the member and
the entire suffix vary independently. This matters for necessity
in the word test.

## Prefix invariance without a desk

Fix a member. In paidCopy (Uniform2752NonceVisibleDirect) keep tag,
head, game, tree and ordinary schema fixed and vary suffix d : Tp n.
The definition of paidCopy allows precisely this. If d and d' agree
at all indices strictly below j, the ordinary paths agree through j.

For a Lean proof use the induction of Uniform2752CoupledService.run_agree.
Its conclusion includes withTape, so either use the empty free set
and first prove withTape p ∅ d = p d by cases and simplification, or
use this direct version. At zero the paths start with the same tree.
At step i < j rewrite the earlier state by induction. Let es be its
history. By len_le, es.length ≤ i. Apply uses_schema from
Uniform2752CoupledSchema to d,d',es, supplying prefix agreement at
every index ≤ es.length. Pass the three equalities to step_agree.
This proves the successor equality. In particular, there is no
hypothesis about a relation between the two future runs.

At a Fresh witness with raw ask q at j, len_eq gives es.length = j
because an ask is live. The length of E = c.entries es is also j by
List.length_map. Hence for every word y one can change d at index j
to y and preserve Fresh, E, q, tag, ordinary rule option at emptyView
and cache miss. The fallback tapeAt is then exactly y. This argument
uses the ordinary path, before any appeal to Matches or projected_paths.

## Exact compatibility for an exhaustive family

Fix b,E,q with frame q = none and q distinct from padding. Collect
the options ordinary.rule es q emptyView at all the Fresh witnesses
of this key, with duplicates ignored. Then

    Compatible (WordAt C b E q)  iff  the option set has size ≤ 1.

For sufficiency use the sole option, or none for an empty set. For
necessity compatible_iff supplies one option p implementing all the
observations. For every option a collected above and every word y,
the varied witness gives p.getD y = a.getD y by Schema.service.
Two distinct constants cannot implement the same function, and a
constant cannot be the identity on the two distinct words 0 and 1.
Thus a = p. This proof even works without a common off-message hash.

With the fixed-word calculation of #668 it remains exactly to show
that fixed and free do not coexist. The apparent escape in #668
where witnesses happen to have fallback w disappears upon quantifying
over the full tape. A single pair with different options suffices to
refute the word test on that family. No such pair is assumed here.

## Exact incidence on the installed population

Write W = 2^256 and fix a visible free key k of #674. Here free
means membership in row7FreeSet, which does not require the ordinary
option to be none. Under #671 count it on ordinary paths. Its time j
is determined by E.length, so there is at most one occurrence per ω.

Apply tapeEquiv of ReaderPopGate47_2752 to the plan with the reserved
prefix still in the row. Hold the row, Tables D and P.spare fixed.
By gridRow, gridPrefix, gridSuffix, gridTag and gridObs in
ReaderSourceObservation2752 the suffix is the varying tape coordinate.
Usability depends on the row key. On a usable row the member
projection of the link is the same row with its eligibility proof,
so changing the suffix leaves the other paidCopy inputs fixed.

For any words y,z swap them at j in this product and conjugate back
by tapeEquiv. This is an involution. Prefix invariance preserves
membership at k in both directions. Under the word conversion of
#671 it exchanges the y and z occurrences. Consequently if N(k)
counts all occurrences, exactly N(k)/W have each word. The same
argument works on any subfamily invariant under current-word swaps,
for instance a fixed row and fixed earlier tape. There is no
conditioning here on signal, obstructions or the eventual assignment.

For any clause assignment in #674 each occurrence contributes at
most W half pairs. Thus a(k,y) ≤ N(k) for every y. If s(k) is
the number of words with positive assigned weight then

    T(k,i) ≤ N(k) max(0, s(k) − K(i)).

In particular if E₀ is the empty-clause weight, it suffices for the
second test of #674 that

    E₀ + Σ_k N(k) [max(0, s(k) − K(i(k))) + W(f − fee(i(k)))]
         ≤ 6 n |Ω| + Δ.

Retain the separate fee test. With row 7 throughout, Δ ≥ 0 and
E₀ ≤ Δ, six excess words per key suffice since Σ N(k) ≤ n |Ω|.
This uses a count of words, without a factor of W on the excess.

## Comparing different hidden menus

More generally partition occurrences of k into classes h invariant
under the swap. Write N_h for their sizes. Suppose assignments from
class h use only words in S_h. For any common retained set L of size
at most K(i), the assigned weight discarded is bounded by

    Σ_h N_h |S_h ∖ L|.

Indeed each discarded word in class h costs at most N_h by the
restricted involution. The best such upper bound takes the K(i)
largest scores Σ_{h : y ∈ S_h} N_h. This choice depends only on k
after aggregation. For example if every S_h fits and one uses S_r
from a reference class, the cost is at most Σ_h N_h |S_h ∖ S_r|.
Thus differences in a small class need only be charged at that
class's frequency. The hidden index must be removed before bidding.

The fixed/free agreement, installed assignment with small discarded
weight, empty-clause estimate, hit totals and remaining replay inputs
are gaps. None of the swap arguments asserts that success, Clear or
the post-run choice of a clause occurrence survives a word change.
