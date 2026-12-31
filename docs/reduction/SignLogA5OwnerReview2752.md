# Paired owner proof review

I checked six paper notes against the A5 sources at
`bramcohen/astra-w19-a5-permit` (`3e6f3dcb0`), using the owner row,
scan and append support at `accb2d352c`. These are distinct source
snapshots. For example SignLogOwnerResumeScan2752 comes from the latter.
The local arguments check out with the qualifications below. This is
a paper review and leaves traversal progress conditional.

## Initialization

**TopTarget (`8d196f71eb`).** Returned.boot supplies the room and
BootFrame for startup_eq_first. Transfer allCounts pointwise by
first_mem on CountCell.bounds. For either normalized place the top
coordinate r is the physical coordinate and is below 412. Apply
sibling_bounds at level zero. Both saved paths read the same low and
high values from the common source tree at this sibling. Substitute
in label, then in both Output.target equations and use entry.prior.
This proves word equality at 0x18f0 independently of the next oracle.
Children alone would allow different values at equal pointers.

**OwnerCounters (`1c16f6e294`).** The modified prologue loads
0x119000 and adds the signed immediate 0xc30, giving 0x118c30 or
1150000. The store fixes only the low half at 0x100010. Preserve it
through allocation and clear, then identify the endpoint using the
same h.total + 390 steps. Ready.frame by itself excludes that cell.
Use the selector and dispatchPad for the full word at 0x18f8.
seekQuiet exports both facts at its actual endpoint. Front.tables
uses the physical count frame and the isolated modelTable transported
by SearchStart.storage. Each callback needs its own table. Initial
credit on each side is 138 × 1150000 + 12127 × 14 = 158869778.

## Local transitions

**OfferPair (`b296caff1a`).** Held carries inputs relative to the
two original seeks, high frames, two tables, equal counts and pad
words, the pad bound and both position copies. Roots.agree transfers
Pair by register equality. It compares words 0 and 1 via OfferBase,
2 through 5 via the two occupied labels, and the remaining zeros
definitionally. Pass and twins fix veto. Both Station proofs, positive
count, and **84845 residual steps on each side** are required by
Front.offerPair. The read premise concerns the two pre-callback
states and is conditional on both Done witnesses returning one.
It still requires each side's links, menu and bounds. On resume,
Done.frame and the debit and pad facts restore Held. Shared pass
and the original position equality give PC and packet equality.
creditResume pays the actual callback and strictly decreases slots.

**RootScan (`c44d48de8e`).** both_scans includes the call, hence
14 per side. Both PCs are seek + 204 for empty and seek + 176 for
nonempty. The sole possible changed dword 0x101058 misses ownerRegion,
position, pad and count. This gives StableWords and hence Held and
the physical retry frame. For a leading w, Scanned.next gives x16 =
w + 32 on both sides. Entry implies w + 28 is nonzero, fits 32 bits
and lies above the cursor. Apply scan_suffix twice with the original
entries to recover the common tail. OffCursor.start preserves every
occupied address. The empty branch preserves all memory.

One distinction matters to a consumer needing **both** empty traces.
The two Steps witnesses and excluded endpoints permit drySteps twice
inside the proof. OwnerWalk.ordinary exports only a physical Prefix
and a model good witness. RootScan does not retain both dry proofs.
Keep them under the endpoint existential if both are needed later.

**HeadWrite (`f481acdc6f`).** The two installed head bases are
0x163b40 and 0x23b090, with exclusive ends 0x163d40 and 0x23b290.
The weaker head_range alone allows base 0x800000. For a head cell
the greatest offset is 508. For a record link it is 28 within a
32-byte occupied record. Both aligned dwords stay inside the heap
since both heap boundaries are multiples of eight. The shared
terminal address lets the physical bound suffice for both stores.
Use the original room and pending zero links for Buckets.accepted.
On failure use unchanged memory. The two exits at seek + 576 and
miss cost at most 2568 each including the call. This stops before
the END advance. The next inventory still has to be established.

## Rank and budget

**OwnerRank (`d48c94216b`).** Rank n + slots s decreases in move
because slots are fixed and m < n, and on resume because n is fixed
and one slot is debited. The separate m + k ≤ n pays for move.
A zero-cost move still needs a strict decrease. Miss uses three dry
steps and 49 − 45 for the retry, hence seven, or eight with full_exit.
The offer branch reserves 84845 in n. The callback bounds 138 and
12265 include the call, with difference 12127 paid by the pad on
drawn resumes. A terminal callback has at least one slot and one
unit of pad reserve available.

I recomputed the schedule totals from LogRows.caps. For depth i
starting at one and capacity v add 2^i v to C, and for i ≥ 2 add
2^(i−1) v² to the nonroot comparison bound P′.

| Height | Capacities from depth one | C | P′ | Tip slots |
| --- | --- | ---: | ---: | ---: |
| 4 | 12250, 2640, 1250, 616 | 54916 | 23224848 | 9856 |
| 5 | 12250, 2640, 1250, 162, 274 | 56420 | 21600368 | 8768 |
| 6 | 12250, 2640, 1250, 162, 77, 211 | 63620 | 21918688 | 13504 |

For the proposed 24500 attempt bound, charge each attempted append
to its free destination slot in frame 2 or 3. This works provided
entry has strict room, each continuing acceptance advances END once
before reuse, neither END regresses, and failure terminates. A final
failed attempt then also has an unused slot. Counting just successful
inserts would omit that case. Proving those transitions belongs to
the traversal invariant.

With the event hypotheses of SignLogAtRequestTraversal2752, the
nine terms in order are 20358400, 46000000, 62916000, 255473328,
500000, 6076800, 1196160, 63620 and 84845. The cold charge includes
eight calls, and the standalone 63620 covers one call per reservation.
The sum is 392669153. Adding one initial credit per lane gives
551538931 per lane, leaving **114772490** under 666311421.
The maximum initial n is 507441643. Front.ownerBudget needs both
Advances and an actual I a b n at this bound or below. Choosing I
identically false satisfies Advances vacuously but supplies no start.
The arithmetic alone gives neither premise.
