# R.14.1 — fixed off the mask, then a failure at L6

Use the physical function and allRows proof of ReaderColumnInputs2752.
Keep Ordinary.installedGate.T unchanged. Here the fresh ordinary
record is Menu.ordinary S H, with H = extend D ∅ h and h the ordinary
table coordinate. The decoded slot supplies S and salt. All field
widths and tags below are measured by reading the definitions at
8d620b04119ddb59f280c9aecfd4ba244a2cfd93.

## Exact off-mask identity

Let O denote this record and G its installed gate. Write I for
originalAt. The replacement P is I overwritten at deepQuery
(seedCell sk l) for form l = seed by S l and at saltQuery sk m
by salt m. These addresses are genuine. O.Δ.bg = H by
ReaderInstalledOrdinary2752.layer and ReaderInstalledDeep2752.base.
Thus O.table restricted to D is I by function extensionality and
extend on members of D. In particular O.placed proves Place for
that original installation.

For q in D off freeP, prove P(q) = G.T(q) as follows.

* If q is nongenuine, P(q) = I(q). By the Nfree filter q is off
  N0. Compare the two Place proofs O.placed and G.place. A deep
  decode must be nonseed at gen, since either other case implies
  FreeDeep. A gate decode must be prescribed, since otherwise
  FreeGate holds. In either case both Place proofs give the same
  word. With neither decode they both give the background.
* If genuine, apply installed_read. In the Salt case write
  n = q.2.toNat. PlayerPathPolicy.Salt gives q.1 = 0,
  n mod 2^64 = 2 and n < 2^448. PlayerPathReal.Gen and
  PlayerPathPay.candA give (n div 2^64) mod 2^128 = sk.toNat mod
  2^128. Thus n equals 2 + (sk.toNat mod 2^128) * 2^64 +
  (n div 2^192) * 2^192. The last quotient fits in 256 bits.
  By salt_value and BitVec.toNat injectivity q is exactly
  saltQuery sk (saltPayload q). Both sides use that salt.
* In the genuine nonsalt case with deepAt = some c, genuine_kind
  gives seed. For last operand zero the packet is exactly the
  overwritten seed address. Indeed deepAt_some and encode_eq
  identify q with deepQuery c. The low byte 231 excludes Coef.
  Expand candS using the noncoefficient branch. The division by
  2^383 gives c.2.1.val by the packet arithmetic in seed_gen with
  last operand zero. Gen makes it sk.toNat div 2^128. Hence
  c = seedCell sk c.1 and both sides give S c.1. For nonzero last
  operand cell_inj excludes every seed overwrite. Ordinary.answers
  gives H q, equal to I q by untouched since request_low is 1.
* With no deep decode in the genuine nonsalt case there is no
  seed overwrite by decode at seed locations. Ordinary.answers
  returns O.table, including at requests.

This proves fixed. Combined with the earlier swaps, it gives
allRows, phys_on_A and the physical overlay equality once the
decoded value is transported. No proof of live stability was used.

## L2 and the limits of the later argument

At each nonseed, non-out packet for U S H, the exclusion proof
in readDeep gives nonmembership in N0. Deep packets cannot be
quarters by deep_row and ring_row in Uniform2752CoupledDisj.
Thus labels_eq first identifies the labels for H and the extension
of mask h, then for H and the extension of mask (overlay A h z).
Both masked hashes agree with H on precisely the packets required
by labels_eq. Evaluate at the locator pair to identify deepZeros.
The cellSwap is now common. The shifted tables agree at q whenever
cellSwap q is outside A.

The L6 claim in Carbon3ReaderHyp2Kernel §1.3 that the **entire
cache** is identical is false for winnerOrdered with the allowed
OwnerInputs. Fix a column and a seed location l. Take a fixed x
different from the upper key half and q = deepQuery (l,x,0).
By ReaderColumnInputs2752 this coordinate is in A for every such
row. Fix the input function

    f.one t s a = ordinaryHash t q

for all slots s and labels a. This is a legal function of the
member, fixed before any overlay. On the fresh product use the
ordinary table coordinate in this formula. offerInputs changes
start and higher only. orderedCache uses Ordered.cache, whose
readOne is exactly f.one (NonceOrderedRequests). Neither winnerData
nor withReachedCatalogBy replaces it. Overlay a different word at
q. On any resulting row with the new ordinary table the projection
cache.readOne at every argument changes, regardless of decoder
slot. This applies even to the same fixed f on both sides. If
ordering is required, order d first as in ReaderWinnerOpening2752.
This example concerns the claimed congruence on rows with ordinary
table h and its replacement. It does not assert existence of a live
row or that a changed cache field necessarily changes the mask.

There is a separate obstruction to invoking R.13.2.2 §5.6 solely
by cleanTab factorization. This same q has low byte 231 and is
not a quarter. Hence cleanTab keeps it. A function branching on
cleanTab h q between two distinct carries factors through cleanTab
by idempotence yet can change under this overlay. That refutes
the generic inference of hv, without testing the particular
normalized top scan. For that choice one needs the actual scan
footprint agreement on cleaned tables.

## Remaining interface

For the Lean owner, the useful L6 target is equality of the mask
and of the shifted decisions. Avoid equality of all cache fields.
Either specify one and two from protected data or show that only
their relevant uses survive in the mask. The inputs must also
specify the underlying row's menu fields and the focused policy.
The replacement proof needs agreement on focusedFoot at the
inverse-permuted addresses, including any Policy.extra. The
R.13.2.2 congruence for offerCarry does not supply this.

Once these facts and hv are established, message_off_gate gives
hm, and §5.6 with the decision equality gives ker_same at the
single decoded value. Transport by fiberEquiv, retaining that
value. Freshness follows from preserved usability for the stated
fresh predicate. With mask equality the physical overlay result
above finishes shifted_live. These stability inputs remain gaps.
The L6 counterexample refutes a step of the proposed proof and
leaves the existential ColumnLaw open.
