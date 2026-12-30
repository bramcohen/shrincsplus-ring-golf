# Five quarter nonces at a first launch

[NonceRisk](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bramcohen/astra-w22-nonce/docs/reduction/NonceRisk2752.md)
needs coverage on the **public** side of the strict prefix. The private
signer's internal calls are not themselves public gate events. The
[population wrappers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/297b9de89/src/ReaderPopulationGates2752.lean)
take hI and hK as inputs. Neither sum asserts coverage. The physical
construction does give the required routing, independently of whether
the particular nonce was examined.

## Domain of the capped signer

At a valid installed place p let n = Physical.owners p. Each tip is
under an owner z < n with side a < 2 and quarter side b < 2. The
quarter index i = 4z+2a+b satisfies i < 4n ≤ 256. Use a natural
bound before converting i to Fin 256, including n = 64. The first
pair lookup at tip index t < 616 gives a half index h ≤ 24, since
the ring of the square enumeration has maximum coordinate floor √t.
The second at h gives v ≤ 4. The smaller caps 274 and 211 preserve
these bounds. This uses the installed pair bytes, not an assumption
that a quarter nonce is the tip index modulo five.

On a miss the two loaded triples are the row-two children of i.
The quarter serial is 2^26 + i·2^14 + 8·2^8 + v·2^32 and the low
header is 231 + 256·widen(packed p). The byte fields do not overlap.
With the two packed labels x,y this is exactly
`ringQuery (Wire.quarter (widen (packed p)) i v x y)` by
[Ring.packet](../../src/Uniform2754CallsAddress.lean) and the
[chain pair layout](../../src/MenuChainSpec2752.lean). Subsequent
unaries have degree < 7. A hit reuses a completed slot and makes no
quarter call. A resumed traversal and the second pass make the same
case distinction, so this covers every quarter top, even before a
failure. The argument uses the usual position, ROM and operand
invariants at menu entry. The five-address deletion set can be larger
than the set actually requested.

## Gate lemma

For any legal site, nonce v : Fin 5 and operands x,y put r equal to
that quarter and q = ringQuery r. The following are the target types
with G a ReaderGateP, F = G.fams and d a Physical.Data.

    d.Q.decode q = some r
    gateAt d.gates q = some ⟨0,r⟩
    gateAt (d.fs o) q = some ⟨0,r⟩
    G.Q.isQ = Physical.isQuarter → FamDisj F →
      gateAt F q = some ⟨0,r⟩

By Physical.quarter_ok the header is accepted. The witness in
QData.decode is r itself, since q has tag zero and Ring.bound prevents
truncation. Any chosen witness has the same packet, hence is r by
Ring.unique. Family zero is definitionally quarter. Apply
gateAt_of_decode with Data.disjoint. That disjointness is substantive:
the middle header has either smaller degree or row zero, recordedData
removes decoded addresses, and upper cells exclude the low byte 231.
Gated.replay changes only the history input to answers and tests, so
the same proof works after ticket annotation. The same argument for
any four-family grid needs just the displayed header and disjointness
conditions. No premise mentions pnonce, availability or activity.

The weaker claim that arbitrary QData supplies this is false. Take
isQ constantly false, one legal site 0, nonce 4 and zero operands.
Then decode returns none by definition even if both Z values are zero.
Conversely setting pnonce constantly false in Physical.quarters still
decodes that address. Thus changing the set of prescribed nonces cannot
by itself establish or destroy routing.

## From a first public read to the wrapper

Suppose at i the Run configuration is ((Raw.ask q k,es),rel) and
cached q es = none. If the left row-two zero is unavailable and
r.x = G.Q.Z (G.Q.zeros r).1 then the first disjunct of QData.Hit
holds. Substitute the gate lemma into OtherEvent with cell ⟨0,r⟩
and that configuration. The quarter Hit ignores the visible view.
Right injection gives

    InputEvent Δ x t tape (OtherEvent G.fams Δ x t tape) i.

This is gridIEP by unfolding at the given exterior and pair, and
gridIE uses the identical expression with the off-table gate.
For i before the marked step, this contradicts the no-earlier-event
condition used in the hI/hK charging proof. Use grant locality and
the absence of any previous launch at p to supply unavailability,
and genuineness of the deleted packet to supply the left equality.
It would be false to infer a hit from routing alone: with both
children available neither missing-side test holds. This lemma does
not establish the population inequalities without the marker counts.

[NonceCoverage2752](../../src/NonceCoverage2752.lean) gives both physical routing lemmas and the first-read implication for placement gates.
