# Reusing later load bounds in Heavy

Approach and estimate for [the size plan](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296083481).
The target is the existing Heavy inequality at 713.58 μG. The extension
lemma, the revised row supplier and the final arithmetic in Lean are gaps.
This note gives no credit toward a verified package.

## Interaction with RS-10b

**Credit zero incremental bytes if RS-10b is used.** At
91cd900c12892b6633534bf934c7b8ee60e1f3d6 the seven pairs below total
79,211 raw bytes, including 31,618 bytes for the Data files, measured by
summing the 14 Git blob sizes in the src tree. The shared buildLoadBundle
generator stays reachable via the other loads. Raw and S2 bytes are
different units. The earlier estimate below applies only to the assembly
without regeneration. Keep this route as a fallback if regeneration
exceeds the time or memory gates, or as an option for reducing load checks.

## What would leave the package

Retain the original first and middle estimates at loads 29 through 45
except for the seven left-hand loads below. At those loads use the
right-hand supplier for every width. Keep Sweep, Final, and the paired
bound unchanged. Replace the all-load interface where it feeds Heavy.
Leaving the original all-load supplier reachable would lose the saving.

Measured on certificate assembly 80971278e9cb342857b67df09417fe06ece6ba2d,
using the emitted S2 member bodies from packer 5ef31bf9c4, the two members
`Uniform2752S1bLoad<q>` and `Uniform2752S1bLoad<q>Data` together cost the
bytes below. Shared headers and wrappers are excluded. Each Data member
is imported only by its matching load in the reached graph, and that load
only by `Uniform2752S1bAll`. These members are on the assembly branch.
The arithmetic inputs below also occur on main at 401068963dc.

| Load q | Supplier r | Measured bytes | Extra early ticks | Extra middle ticks |
|---:|---:|---:|---:|---:|
|33|34|140097|43364202|750819|
|35|36|143264|22288526|407074|
|37|38|145696|12489014|307067|
|39|40|149171|9733106|293879|
|41|42|150007|12465787|300763|
|43|45|150716|13633162|1594594|
|44|45|147756|2093885|319218|
|Total||1026707|116067682|3973414|

Estimated net saving is 0.93 to 0.99 MB allowing 37 to 97 kB for
replacement proofs and dispatch. Do not add Sieve, first books or other
savings on these same members. Estimated kernel effect is to remove 21
width rows of concrete checks and add generic finite-average proofs plus
the small rational comparisons below. There is no time or RSS measurement.
The averages must be proved symbolically.

## Candidate extension lemma

Fix a width index k, put u = 16 · 2^k and write p(q,j) for
`prob q (deepAt j k q)`. The needed comparison is

    (1 − 4/u) p(q,j) ≤ p(q+1,j).

Condition on the old bucket and target satisfying deepAt. In
`Alias29ContactsRepair.First`, failure of Immediate gives a bit for
which no old site at time j+1 is a parent of the corresponding child y
of the sibling s. Append one independent ticket. Disallow tickets whose
site at j is a parent of s, or whose site at j+1 is a parent of y.

For fixed turns each site is injective in the initial owner. Each fixed-bit
step doubles modulo 2049 and adds the bit, and 2 is invertible modulo 2049.
Each child therefore has at most two parents. The two exclusions together
remove at most four owner values. The route in `Alias29Layout` is a pair
with first component in Fin 64 and second in Fin (2^46). Fixing the second
component and ranks leaves the first uniform. Its residue modulo u is
uniform since u divides 64.

An allowed ticket cannot visit s or send to s at this step. In particular
it cannot supply GoodSend regardless of its digit. The selected child y
still lacks a parent, preserving failure of Immediate. At earlier dates
Direct or Immediate persists by inclusion of old witnesses. Regular
persists as well, by joined_mono, inclusion for GoodSend and the existential
witnesses for each Guard clause. Use the valid part directly since covered
alone allows an exception at date zero. Thus the same first date survives.

Average the indicator inequality over an appended ticket, then over the
target and old bucket, reindexing Bucket (q+1) as Bucket q × Ticket.
When the old event fails the lower bound is zero. Iterate and sum over
each of the two fixed date sets separately. The proof needs no monotonicity
of the retained predicates, optimized rates or schedules.

## Arithmetic and interface

Tick columns are measured by exact rational arithmetic, rounding up
separately per width and date band. To reproduce them, use the bank at
index q itself in `Alias29Pooled`. For each listed pair and each k form

    R = pooled(k,q) / pooled(k,r) · (u/(u−4))^(r−q).

The denominators are positive on these pairs. This uses cancellation of
the common weight factors in W, or equivalently cross multiplication.
Take F and M from firstOriginal and middleOriginal in
`Uniform2752LargeOriginalCaps`, indexed by load minus 29.
The only revised-price credit is at (k,q) = (1,29), which is retained.
Sum the following differences over the three widths for each table row.

    early  = ceil(R F(k,r)) − F(k,q)
    middle = ceil(R (M(k,r) + 21242)) − M(k,q)

At r apply early_unrestricted and MiddleBand.unrestricted before
extension. The latter adds W(k,r) times MiddleBand.charge, equal to the
weighted middleSpill. Every such term is nonnegative and bounded by
21242 by spillTotal because r is live. This deliberately loose bound
is inside the multiplier. Keep the original full spill allowance for
retained loads, dropping omitted terms by nonnegativity.

Use large_rows with keepAll and the following exact target caps.

    Sweep     5284316
    Early     388974387 + 116067682 = 505042069
    Middle    9256927 + 21242 + 3973414 = 13251583
    Final     114961936
    Total     638539904

The measured arithmetic comparison is
109 · 4002 / 4379 + 638539904 / 2^20 < 71358/100, using both_le.
The extra 120041096 ticks exceed the single-ceiling estimate on the
issue by 20 ticks because the two bands and widths are rounded separately.
This spends the same allowance as any other relaxation of Heavy.
The existing fixed-cap large_note cannot be reused unchanged.
