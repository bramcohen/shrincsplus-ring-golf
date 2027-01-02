# Preselecting physical reader marks

## Approach

This supplies a lower bound for the payment v on a usable key in
[the scalar reader argument](ReaderScalarSource2752.md), equation (4).
It applies to any ReaderLeaf with the bid field left free. Choose the bids
once per panel, before the physical atom is drawn. Even the query can be
ignored. The only information the construction reads is the length of the
annotated history.

## Estimate

The fee is unchanged from the uniform row-seven desk. The estimated
additional charge to the certificate is zero μG. The analysis below gives
an exact finite average and two rational lower bounds. No evaluation of
the product of all possible desks is needed in the kernel. One generic
finite-sum induction suffices for selection. Kernel time and memory for
the new proofs are unmeasured.

The final two runs of [reader_scalar_source.py](scripts/reader_scalar_source.py)
use the same baseline, overlay, shaker and UTF-8 measurement as the
scalar note. Run `python3 tools/replay_notes.py reader_scalar_source`.
Starting from the thin scalar roots at 60,835,263 R4 bytes, adding
PhysicalTag.covers, Bid.guard and Desk.quote_history measures 60,861,960
bytes. Adding len_eq as well measures 60,865,767 bytes. The latter adds
30,504 R4 bytes over the thin roots, an estimated
24,444 packed bytes at the RT-14 ratio.
This prices existing support only. It excludes new proof text and
assumes the short proposal case split is written locally. Importing
the installed winner to obtain row7_covers could erase the advantage.
There is no saving against the conditional certificate.

## Worked argument

All counts, rates and inequalities below are derived exactly. Use the
same source pins as the scalar note. Put q = Q−2, n = q−4, H = 2^127
and f = floorQ = 2^(-128). The reader hypotheses give q ≥ 4 and n ≤ H.
Fix the adversary, tag and failure value. Fix carry, coins, public key,
back, selector, payload and partialWord. For the law μ use atomLaw at
q, gameAt and optionsAt for this tag. Write u for the resulting atom,
d for its tape and j for an element of Fin n.

Define m(u) and h(u) by counting the following events on walkViews.

* For m count asks with no frame that are padding or uncached.
* For h count unframed uncached nonpadding asks outside Form.

These are isRow7FeeSnap and isRow7FreeSnap in ReaderRow7Suffix2752.
In particular 0 ≤ h ≤ m ≤ n. Let s(u) be the indicator of signal on
terminalCore. All three variables and the positions counted by h are
independent of the choice of bid in the following deterministic sense.

* ReaderLeaf.physical uses the bid only through cls. Desk.panel ignores it.
  Slot.selected and optionsAt read the same input scan and failure value
  for every choice, so the atom weights are unchanged.
* PhysicalTag.tree uses the fixed coins and public key. The service in
  walkViews uses the panel, opening and suffix tape. The labels are fixed.
* In ServiceTag.clocked, the classifier changes policy.choose. The player
  reads only policy.x, pg and channels, which stay fixed. Therefore the
  erun defining terminalCore and hence its signal stay fixed too.

### Reading the index

At any counted free ask the visible history has length j.val. Indeed
walkViews observes the session of the run after j.val steps. The encoded
tree uses unpack, which preserves the done constructor. An observed ask
therefore requires a live underlying run. By len_eq in
Uniform2752CoupledService the run history has length j.val. Equivalently,
prove this by induction. The initial history is empty, a done state cannot
become live, and both live constructors prepend one event. In session the
history acquires the padding prefix and the issue records are encoded.
Panel.strip_history removes the padding and the maps preserve length.
The classifier uses precisely this stripped list by Desk.quote_history
since the free query is outside Form.

### One desk per vector

Put N = 2^256 and use the bid capacity from Uniform2752ReaderIncidence.

    K = 2^71 × ⌈2^64 / 135⌉ = 322638096043556469568787138910193975296
    p = K/N = physicalCap 7 = 136642548694144827 / 2^185 ≥ 128 f / 135.

Choose a subset A of K answers, possible since K ≤ N. For a vector r of
n answers, the bid at history length j.val is row seven, enabled, with
target {w | w XOR r(j) ∈ A}. Use zero shift outside the range. XOR by a
fixed word is a permutation, so every target has size K. For fixed w
there are also exactly K successful choices of the shift.

Let J(u) be the free positions. For this desk the rational terminal bill is

    f m(u) + ind(s(u) = 1 or ∃ j ∈ J(u), d(Suffix.idx j) XOR r(j) ∈ A).   (1)

For detail, proposed and seedBid give silent row eleven on absent
snapshots, silent row zero on non-asks, framed asks and cached nonpadding
unframed asks, silent row six on unframed padding and uncached unframed
nonpadding Form asks, and the desk bid otherwise. All use at most one tick.
The link domains in prefix_of_links are therefore empty, as in row7_covers.
Transport this prefix budget by views_eq. By actual_bid each suffix tick
is the guarded corresponding proposal. The silent targets are empty and
Bid.guard preserves each free target by the count above. Rows six and
seven each pay f and the others used here pay zero. All fees are
nonnegative, so the individual casts preserve their sum. The definition
of suffixHit and the single disjunction in terminalPay now give (1).
For a lower bound alone, applying row7_covers to the event in (1) suffices.
The calm service from panels_service admits bill_mean, so the expectation
of (1) under μ gives the payment in the scalar note.

### Selecting the vector

At fixed u the fraction of vectors missing all of J(u) is (1−p)^h.
There are N−K choices at each free index and N at every other index.
This uses distinct indices even if the queries or tape words repeat.
The exact mean of (1) over vectors and atoms is therefore

    Eμ [f m + s + (1−s) (1−(1−p)^h)].                              (2)

Swapping the finite sums gives one vector whose mean bill is at least
(2). This is an expectation over atoms for a single deterministic desk.
The vector cannot be selected separately on each atom.

One can also select targets successively, obtaining an exact improvement
term. Start with residual mass Eμ [(1−s)(1−p)^h]. Before step j replace
1−s by the indicator of no signal and no earlier hit, and replace h in
the exponent by the number of free positions at or after j. For each
visible key a at a free step j, put weight

    W(a,w) = Σ μ(u) × (1−p)^(number of free positions strictly after j)

over atoms surviving so far with this visible key and d(Suffix.idx j) = w.
Use the K heaviest words for each a, breaking ties arbitrarily. This
selection uses the law, including future events, to define a fixed
function of the visible key. The realized bid sees only that key.

The old residual contribution of a is (1−p) times its total weight.
The new one is its total less the selected weight. Thus the decrease is

    Δ(a) = sum of K largest weights − p Σ w, W(a,w) ≥ 0.

Nonnegativity follows by averaging over translations of A. Positions
which are not free do not change the residual. The length lemma prevents
conflicting assignments between steps. At the end the residual is exactly
the miss probability including absence of signal. Telescoping proves that
this more general desk earns (2) plus the sum of the decreases. There
is no division by the mass of a visible key, even on null histories.
This is a guarantee for this selection order, without an optimality claim.

### Rational bounds with no large powers to evaluate

Set g(i) = 1−(1−p)^i. The increments p(1−p)^i are decreasing. For
0 < h ≤ H their first h terms have mean at least that of the first H,
so g(h) ≥ (h/H) g(H). This inequality also holds at zero.

Put D(x) = 1+x+x²/2+x³/6. For x,y ≥ 0, expanding gives
D(x+y) ≤ D(x) D(y) by the nonnegative terms of degrees four to six.
Also (1−p)D(p) ≤ 1 by expansion. Induction gives

    (1−p)^H D(Hp) ≤ ((1−p) D(p))^H ≤ 1.

As Hp ≥ 64/135 and D is increasing on nonnegative arguments,

    2 g(H) ≥ 2 (1−1/D(64/135)) = 8919424/11840837
            = 3/4 + 155185/47363348.

Using 1/H = 2f now gives g(h) ≥ 3 f h / 4. Substitution in (2) yields

    Eμ [f m + 3 f h / 4 + (1−3 f h / 4) s]
      ≥ f Eμ m + (3 f / 4) Eμ h + (5/8) Prμ(signal),

since f h ≤ 1/2. The same improvement sum can be added to either
bound when using the successive selection.

## Gap

Use (2), or its improved version, for each supported usable key, and
one on unusable keys. A sufficient remaining comparison is that the
mean installed score minus this lower bound under the actual key law
is at most debit. This comparison is unproved. The construction does
not identify the free positions with any installed events, or grant
extra fees for framed asks. The reached estimates and joint certificate
sources are also still open.
