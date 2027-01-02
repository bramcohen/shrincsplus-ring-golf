# R.12 — a common full fee and an exact mark capacity

Paper continuation of #573 and #579 at 8dd9e3b6b7. Table entries,
tags and widths measured by reading Uniform2752FinalPExtMeterRates,
Uniform2752ReaderIncidence, Uniform2752ReaderFee, ReaderInstalledLiveFees2752
and the source definitions below. Counts are exact deductions.

## Remove balance and fee choices

Use Action.guard true none at every free key, or use the more general
priced bid below. This pays row 7 = floorQ with k = 1 regardless of
the hidden classification. Bid.rate keeps that fee. At any natural
balance e the test 1 ≤ e+1 succeeds. Thus there is no balance feasibility
obligation for these choices. Form and padding pay the identical fee
through row 6. All other forced cases have nonnegative fee.

Count in the actual posterior suffix the number N of present unframed
asks which are padding or uncached. The total rateSum is exactly
N * floorQ by act, including repeated padding. In the installed suffix
count J positions with a nondefault r6Kind. Every charged row is among
6, 1, 2, 7, 10, all with k = 1. ActionRate.Valid bounds each fee by
floorQ, and the default fee vanishes. Hence J ≤ N suffices even if
the two walks differ. Under matched snapshots the injection is the
identity whenever charged queries are unframed. First is an uncached
Form, Star is padding, and the remaining event definitions require
a cache miss. Check frame exclusion at the charged packet, especially
for any user-supplied upper set. A sign or a cached nonpadding read
cannot cover a positive fee by itself.

## Keep the fee while allowing marks

For each free visible key (b,E,q), let L be a set of required suffix
answers at that key across **all** copies. Desk.bid permits an arbitrary
predicate. Use bid ⟨7,true,fun w => w ∈ L⟩. Its exact Priced test is

    card L ≤ 2^71 * ((2^64 + 134) div 135).

Multiply physicalCap 7 by 2^256. Bid.guard then preserves the predicate,
so every designated answer is marked. This works even for unrelated
projections. For instance two answers 0 and 1 fit this set but cannot
share one Action.guard target because projection 121 135 differs.
If the consumer demands the Action syntax, one common projection
suffices instead. For the unrestricted priced desk, construct the
incidence problem with one vertex for each visible key and answer.
Each copy requiring η without signal contributes a clause containing
its free vertices. Choose vertices meeting every clause subject to the
displayed capacity per key. This is necessary and sufficient for
priced row-7-only free bids by taking their target sets in reverse.
An empty clause is a genuine obstruction for this family.

## Response fields that can be fixed before solving the clauses

Use the posterior lookup and pinned source of #573. At a sign with
posterior none one must still evaluate the installed issue. In concrete
terms the desired output is none if the Wins opening is absent, the
catalogGuard fails or the backedBy set is empty. Otherwise it is the
pack of the chosen backed row. In particular, if all occurrences at
a key have one of the absence conditions, set P to none. For a common
issued key use Reached.prefixOpening under PrefixMask and the common
packed receipt if available. The two outstanding comparisons are
absence versus presence and equality of the packed outputs across
sources. Within-source receipt coherence alone cannot compare them.

For reads, use the spliced tag table x. Framed answers use the posterior
indicator as in #573. Padding is outside the message and quarter edits
and the deep and gate decodes must be checked for the chosen menu.
At unframed, nonquarter addresses off the splice, every **some** reply
of the ordinary rule is the same x(q) on D. Indeed base.bg is h,
a returned deep word uses the genuine operands so prescribed gives
h(q), gateOther defaults to h, and a returned gate word equals h by
the recorded, upper, quarter and painted middle word laws. Outside D
use the common extend default. This leaves just one conflict at such
a key: some x(q) and a fallback unequal to x(q). If there is no some,
choose none. Otherwise choose some x(q) unless that conflict occurs.

More explicitly before any successful issue, tickets is empty and
grantTicket makes available false. Hence deep seeds and every decoded
nonseed (unary or pair with missing input) use none. Quarter ans also
uses none. For later quarters returning some, Presc identifies both
zero operands and phiShift_at_zero supplies the common tag word at
the canonical zero packet for a tuple cell. Use that word instead of
x(q) in the same conflict test. This step requires the tuple-cell
representation, not just isQuarter. Repeated queries reuse the cache.

## Limits of the conclusion

For each actual message word y compare decoderP point2752 (quietScan
carry) f y with pick (mark pair) y filtered by held (Wins D), returning
y.toFin on acceptance. The right side follows by winnerAccepted and
Signing.digest. The left side splits into the strong posted mask and
the usable wide test. A law on uniform words does not supply this
pointwise equality. Match.maskOpening uses acceptedAt f and DispatchCuts,
whereas the winner installation uses Wins. Neither equality of those
masks nor the required cuts follow from start pinning.

The concrete cross-source P comparisons, mixed fallback conflicts,
post-issue quarter representation, J ≤ N for the resulting paths and
the mark clauses required by the machine remain gaps. Defining η to
be marked alone would move the obligation to h_machine. The fee and
capacity calculations remove the need to reproduce hidden R6 choices
but do not prove these path or machine statements.
