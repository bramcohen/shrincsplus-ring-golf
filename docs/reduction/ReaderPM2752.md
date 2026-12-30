# PM on the installed population with the raw table retained

Scope is [ReaderMeasureProof](ReaderMeasureProof2752.md) §4.3 and the
post-exchange equality in [ReaderR9Proof](ReaderR9Proof2752.md) §1.
Use the capped SignerLog.sub (SignLogCode2752 digest eb9d8170…).
The marginal is of the **whole** installed population. Neither a
successful signing run nor a completed service prefix may be assumed.

## Exact deterministic interfaces

Use Physical.Data d, SitePlan p, DigTab H and opening o from
Uniform2752ReaderPhysicalSite. For fixed key sk and genuine table I set
N = d.free p H o sk and O = d.outside p H o sk I. For every assignment
w on N set T = fillFree O w. Then

    d.Installed p H o sk I T
    placeT (d.fs o) (d.layer p H o) (d.bg p H) sk T = T

and both statements remain true after destFull S T u for every
Adaptive S on N. In particular there is no Installed assumption here.

Indeed Data.gd supplies GateDisj, and Data.hI supplies equality on
**all** Gen addresses from genuine_word and all_sites. Off N, T = O
by definition. Apply place_fill_iff backwards to get Place and the
genuine equation, hence deep, gates, rest and genuine together.
For the fixed point split deepAt first. The nonseed matching branch
uses deep, every other deep operand is copied. In particular on bottom
seeds the distinguished second operand zero uses the selected word
from I and every other matching secret operand its own frozen word
from I. Never identify those words. With no deep hit, split gateAt.
A prescribed hit uses gates, an unprescribed one copies T. On neither
hit use rest unless genuine, when T is copied. This is an equality of
functions on Query, so also covers the zero extension when the common
background off D is zero and free and genuine domains are in D.
Finally exchange_fill gives the same construction with dest S w u.

## Which machine facts enter

* Installation uses exactly Images.request seed a. ImagesFill.select,
  read_installed and untouched give injection, fixed raw content and
  all other reads. The request has low byte 1 by CoupledInstall
  wirePrf_toNat and hdr_low. Ring packets have byte 231 by CoupledDisj
  ring_low. Physical.ring_inj (ReaderPhysicalKinds) separates the full
  records. No examined-nonce restriction is used.
* For the actual placement data, Physical.Data requires selected,
  fixedIn, different, unique and live (ReaderPhysicalGates). The first
  four concern middle candidates. On a menu built by indexing the
  examined trace, take a single record per distinct query, with its
  actual selected predecessor indices. Keep first occurrence, since
  repeated reads at the same address have the same table word.
  The live equality concerns chain operands, not the result of a
  signing attempt. Use the exact indexed packet induction of
  [ReaderIndexedPackets](ReaderIndexedPackets2752.md), not tp_index
  alone. ReaderProgram.kth_agree and ReaderPlaceLayers.allSched_tp
  give agreement along earlier answers. The input of the next
  chain step is determined by the full earlier endpoints and start
  digit, so the forward evaluation and its transcript provide the
  same operand. These are obligations of constructing d from a trace.
  No R10 pre-guess availability or sign-grant predicate occurs in
  the two displayed conclusions.
* Exchange requires a schedule fixed on each fine class, with
  membership, freshness and prefix dependence as in Coupled.Adaptive.
  Only suffix and free coordinates vary. A proof that a concrete
  service supplies this partition is FF (§4.4), separate from PM.
  If rebase is used, keep the raw coefficient table, key and private
  coins fixed and apply the corresponding deterministic change of
  coordinates to both sides. A source transcript or success flag
  need not be invariant and must not be retained.

## Counting after exchange and deleting a tuple

Fix the raw table, key and coins. For each fine class take its exterior,
free assignment and suffix enumeration as in §4.4. For every statistic
G of the table, exchange_sum gives equality of the two double sums.
Multiply by the common multiplicity of that class. For unusable
classes use reflexivity. Sum **before** restricting on any activity.
The source marginal is the original installation with uniform full
input z on D, with common replica multiplicity. One can see this by
enumerating that input first. Every read of a new address fixes its
own z word, a repeat fixes none. Completing a trace by all unobserved
words recovers every z exactly once by deterministic replay. Installed
addresses keep the overwritten z words as unused coordinates. A
permutation of input addresses chosen from previously fixed data is
inverted at the same stage. This includes owner rebasing by row-two
zeros, computed from deep data first. On success the three adaptive
key addresses each consume one word, on failure none if no key
queries are made. In both cases all remaining words are carried.
An extra independent suffix gives a common factor. Equivalently this
is the source count in §4.3. The conclusion holds per fixed raw
table, so its layout mixture need not be uniform.

For the constant multiplicity formulation of NonceRisk.hI, fix a
retained value t and its tuple of distinct genuine quarter addresses
E(t) in D. Let π include everything in the destination except those
words, including the deep data determining E. For any x,y of the tuple
type apply the transposition x ↔ y to the restriction of z to E(t),
leaving its complement fixed. This operation is an involution on the
**entire** input type even outside the fibre, since E(t) is fixed.
Installation commutes with it by the byte separation and untouched.
The test π = t is invariant in both directions, since the retained
deep data and all other answers stay fixed whenever π = t and the
operation is involutive. Thus counts at x and y agree. Use the count
at a fixed default tuple as mult, allowing zero. Transfer each indicator
through the full marginal, then sum against arbitrary rational g.
This yields exactly

    ∑ z with π z = t, g (v z) = (mult t : ℚ) * ∑ x, g x.

The transposition acts on the original uniform input, never directly
on a fine class. The examined quarter packets can be prescribed inside
such a class. Keeping the class label would invalidate the argument.

## Integration boundary

The Lean targets here are the installed fixed point, exchange on
these assignments, and constant multiplicity from installation and
the full marginal. They do not alone construct Physical.Data or FF
from a program trace, or identify a separately supplied population
with that enumeration. These joins must use the same recorded history
and the same raw table. No Lean validation is claimed by this note.

## Completed copies without a destination-law assumption

At b1-completion, ReaderCompletionBase2752.places_reader has, at
fixed raw replica, coins and key halves j, a split ψ : X ≃ K × C(j)
of the uniform input X = D → BitVec 256. The whole copy vector W
stores one completion at every exterior and pair. For each k the
selected coordinate has type C(j). Write aₖ for its projection.
Fix any permutation Fₖ of C(j). It can be identity on unusable k
and the conjugated exchange on usable k. Then for every G,

    |C(j)| ∑ k,w G (ψ⁻¹(k,Fₖ(aₖ w))) = |W| ∑ x G x.

For each k split W by Equiv.piSplitAt into C(j) × Wₖ. Sum out Wₖ
and reindex by Fₖ. Multiplication by |C(j)| gives the common factor
|W|, independent of k. Sum over k and reindex by ψ. This does not
condition on the selected coordinate. Apply it twice to the two
tuple indicators composed with Images.install. By installed_flat the
right sides agree. Cancel the positive |C(j)|, then sum over raw
replica, coins and halves without needing equal |C(j)| across j.
The count at the zero tuple therefore supplies an integer multiplicity
on the actual completed product. This proves the weighted identity
also for any bijective reindexing of that product. In particular a
step that permutes the suffix jointly with the table must include the
suffix in the completion or in the discarded coordinates, never fix
a suffix value during that step.

## The retained projection for the physical quarter tuple

At p use J = Fin (4 * owners p) × Fin 5. Cast the first coordinate
to Fin 256 using owner_cases, which includes the equality case 256.
For a pair of zero labels per site use Wire.quarter at widen (packed p).
Its site and nonce fields recover the index, giving a ring embedding.
Each such packet satisfies Physical.quarter_ok. Assume D contains
the quarter queries, as follows for the full book.

Read the deep data first through the table obtained by zeroing every
valid quarter cell (at all positions). This operation is only an
argument to the zero computation. A computation using deep rows
2 through 45 cannot notice the change by ring_row, since every valid
quarter has row 1. Let e be the resulting embedding into D.
Retain the base index data, the computed labels and the original table
with only range e erased. Return the original table restricted to e
as the tuple. On a fibre with given labels use exactly their e in
grid_pm. Changing the tuple keeps the table with all quarters zeroed,
hence the labels and e. It also keeps the final erased table, proving
keep. Equality of the retained labels identifies the actual read with
the fixed e, proving read. This proof uses neither cache activity nor
a decision about which nonces are examined.
