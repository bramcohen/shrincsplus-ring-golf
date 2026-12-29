# The four-family reader bill at 2,752 bytes

This connects [Reader service §4](ReaderService2752.md) with the
pointwise count and budget in [Reader path §3](ReaderPath2752.md).
The inequalities for the mean numbers of hits remain separate.

## One history for both operations

Strip four launch entries. Each remaining read stores its query and
answer. Each issue stores its message, opening and optional payload,
including an absent payload. Re-encoding this list gives the history
obtained by recording the openings on the original walk. The proof is
by cases on one entry followed by mapping over the list.

[Gate replay](../../src/Uniform2752ReaderGated.lean) composes the
answer and input predicates of each family with this history map.
The decoder, prescribed predicate and installed word are unchanged.
Consequently the nominal free set agrees for every opening function.
On the empty coordinate type there is only one visibility function.
These facts identify the actual partial answer after specialization.
The comparison also requires separation from frames, padding, forms
and deep cells, and the prescribed and background table identities.

## Tape law

[The prefix split](../../src/Uniform2752ReaderShift.lean) identifies
a tape of length q with a four-word prefix and a suffix of length q−4
when q ≥ 4. Fix the prefix. The adaptive schedule must use only earlier
suffix words to select a free address, and each address can be used at
most once. Swap the current tape word with the word at that address.
Given the two outputs, recover the source tape left to right. The
prefix and already recovered words determine each next swap.

The resulting permutation preserves the sum of any statistic of the
destination assignment for fixed prefix. Summing over prefixes and
normalizing the tape sum gives the fair-tape identity, also under a
mixture of exteriors with constant mass per free assignment in each
exterior. Applying this to a completed source still needs its joint
law and the identification of the free coordinates.

## What an input hit pays

The [board](../../src/Uniform2752ReaderBoard.lean) uses one decoder
for the partial word and the free predicate. On prescribed gates it
clears the ordinary output mark while keeping the same input charge.
Linked actions precede ordinary actions only at free linked packets.
A ring packet has low byte 231. A legal chain packet classifies as a
chain. Neither type can enter a linked stage.

| Input witness | Test selected before the read | Count | Opportunity price |
|---|---|---|---|
| Deep | First missing operand | D₀ | f at (45,34), v at (45,33), otherwise m |
| Quarter | First missing side | D₀ | m |
| Middle unary | Hidden selected variable | M | γ′ |
| Middle half | First eligible side | M | γ′ |
| Recorded | No hit | — | — |
| Upper chain | Live operand at an unavailable step | A | rateP0 at the start, otherwise rateC |

At a deep input witness the row and degree fields exclude a bottom
seed, since seed cells have no missing operand. The low byte excludes
the other seed forms. At a quarter or middle witness the tested side
forces the live flag. The recorded family has an empty hit predicate.
For an upper hit the chain hypothesis supplies a legal chain query.
See [deep reads](../../src/Uniform2752ReaderDeepRead.lean) and
[family hits](../../src/Uniform2752ReaderFamilyHit.lean).

For every suffix index i let hᵢ mean an actual input hit. Count hᵢ
once according to the proposed bid, using nonzero low fee, live middle
or nonzero high fee. These three predicates are disjoint by the row
numbers. The case split above gives at least one on hᵢ. Therefore

    1[∃ i < q−4, hᵢ] ≤ ∑ᵢ 1[hᵢ] = D₀ + M + A.

[The account](../../src/Uniform2752ReaderLogAccounts.lean) computes
J, H₀, Z, H and D⋆ from the same walk. The identity for the bill uses
every opportunity, including any unfinished padding and repeats at
the padding address. Setting the account to zero off usability
preserves the budget and the count inequality with the hit event
restricted to usability. To use one J per exterior across all secret
pairs, one must still supply the common service walk on that exterior.

## Finite checks

Run `python3 -I -B docs/reduction/scripts/reader_gate_bill2752.py`.
The [script](scripts/reader_gate_bill2752.py) checks all 4,096 binary
exchanges for one adaptive schedule with four prefix bits, five suffix
bits and three free cells. It checks the 28 row and activity cases
and 128 small examples of first-side selection. These tests exercise
the local identities only.
