# The exact retained front interface

Pin the consumer to 1b6c2425612319496d2788a0e18fea44dd1d123e.
The supplier root is the historical RetainedFrontBound blob
8094f0511934f17a8e8b054f0d1b22bd21e299dd. It is absent from
that consumer revision. No link or compile is assumed.

## Required facts

In Uniform2752RetainedWireBounds the front field of Recorded.Tables
supplies physical_of_tables on j in [0,26) and [26,36). Both
ranges together use all j below 36. In Uniform2752LargeFirstReadWireConcrete
the premise Board.frontCheck is exactly

    ∀ i : Fin 7, (upperRef 29 (Recorded.firstRate e j b) (5-j) b Q29.K).getD i.val 0 ≤
      (Recorded.price e j b).front i

under the endpoint and support hypotheses of Tables.front.
concrete_funding uses front_price at zero and each successor. No
comparison of totals can replace the pointwise comparisons. For
example swapping two unequal entries preserves the sum and
violates one direction at one entry.

The endpoint reduction in Recorded.all gives 1,2,3,4,5,8,13,20,33.
Support at k=1 is automatic for false and j≥4 for true. Write
r=firstRate e j b and f=min (5−j) 2 using Nat subtraction.
The following is an exact reduction of the demand at these
revisions. The lookup and grouping facts below still need finite
Lean checks on the integrated blobs.

* True has 288 calls. Let x be ceildiv of r(r−1)(r−2)·2^224
  by 2048^3. At j=4 only index 2 needs x. At j≥5 index 1
  needs x and index 2 needs 2x. All other left sides are zero.
  The only (r,1) is (30,1), and (r,0) uses all twenty rates.
  There are 41 nontrivial comparisons after sharing. This branch
  uses no sieve theorem.
* False has 324 calls but only the following 38 distinct (r,f).

| f values | r |
|---|---|
| 2 only | 30 |
| 0,1,2 | 31,32,33,34,35,38,43,50,63 |
| 0 only | 36,37,40,41,45,46,52,53,65,66 |

For each false pair choose the recorded front vector at any one
witness. Denote it by P r f. Prove by closed lookup that every
call lands in this menu and its recorded front equals that
representative. The script finds exactly one packed word per
class and distinct words for all 59 classes across both branches.
Alternatively compare the seven digits directly. The raw tariff
projection is Raw.front, taking digit z of width 225. The
remaining numerical supplier consists of just these 266 facts,
expressed as one family for the listed pairs and z < 7:

    ((sieveRef 29 r Q29.K).getD f []).getD z 0 ≤ P r f z

Necessity follows by instantiating one witness and Fin index.
Sufficiency follows by substitution and the true branch above.
This is a count of distinct requested comparisons, not a lower
bound on the number of proof steps. Middle and transport remain
separate. Neither rowL, rowB, HBr, tree structure nor a literal
table of all 420 values is part of the consumer type.

For an alternative supplier use capsOf 29 Q29.K = caps29. The
five windows have maximum 202 by the three-word book lookup, so
adding 29·(2^(k+2)−1) gives [289,405,637,1101,2029]. By the range
map lookup for f and z and foldl max, the 266 inequalities are
equivalent to

    ∀ h < 8, ((List.range 3).map fun a =>
      if f ≤ a then HRef 29 r caps29 h (7*a+z) else 0).sum ≤ P r f z

for the same indices. Induct on a list to show that a maximum
fold is at most P exactly when its initial value and all members
are at most P. Zero is automatic. For rate 30 only columns 14
through 20 occur. Each other rate needs all columns through
the f=0 sum. In particular the maximum is taken **after** adding
the applicable columns at a common h. Independent maxima can
increase the bill. The existing supplier gives the seven bounds
by sieve_le followed by rowB_eq. All 4284 comparisons using rowL
or the true formula are exact equalities to the recorded price.
This leaves no upward rounding room on those intermediate bounds.
It does not prove tightness of sieveRef itself.

## Input audit

Run python3 -I -B docs/reduction/scripts/FrontConsumer2752.py DIR.
Use FrontPayload2752's frozen front.tsv and cuts plus FullScope's
edges. SHA256 of stdout
0e2f22da880b822498630d0da5aed68a7ef70cc75f0fa3e05931c9f67229f932.
Omit DIR to audit only the numerical seam. The parser uses the
datedRow branch digits at j+1 through j+9 or j+2 for false or
true respectively. Round the maximum up by division by 32.
The Raw selector lines are checked by index and support flag.
The audit uses the stored rowL, not an independent proof of HRef.

In the frozen graph the evidence root has no incoming edges.
Taking the twenty ExtraR seeds directly still reaches all 154
other exclusive files. All rates occur with false. Thus removing
only the top file can release at most 33661 cleaned bytes before
pricing a bridge. The guarded screen removes 39458 B elsewhere.
Keep the top file intact as it is outside the cuts extract.
The resulting 16986704 B split as follows.

| Historical dependency | B |
|---|---:|
| BinsData | 4997844 |
| ColData | 4240154 |
| SetsData and ShortData | 3693737 |
| ColGroups | 674911 |
| FrontMainR | 1431577 |
| FrontExtraR | 303266 |
| FrontAgg and FrontMenus | 505488 |
| FrontBound | 33661 |
| Other support | 1106066 |

With SSC, CS and BP2 at their full source assumptions the
residual becomes 6964293 B, including FrontBound and before new
wire code. This arithmetic excludes changes in the common imports
of the consumer and cannot be added to a fractional pruning
estimate. Dropping the 155 files requires a new supplier of the
266 facts and rechecking the whole dependency graph. The new
one-kernel-pass policy supersedes the earlier two-pass timing
sensitivities. No time saving is booked for this audit.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 3.2.3.1 W17.FC | 4 arithmetic | astra-w17 | FrontConsumer2752 current interface, no replacement credit | 0 | 0 | 0 |

## Upstream arithmetic replay

For the same W17.FC row run python3 -I -B
docs/reduction/scripts/FrontInputs2752.py. Stdout SHA256
fa1238cc7c339f17a4466158e0b4fb2a9061092935050b21aac816e61daded78.
At 3ebc9588313a461fe839d02c28a575bafeb3e74a the twenty MainR
and twenty ExtraR sources agree with the frozen front inventory.
Read each sparse series with zero default, checking uniqueness
of indices before using dictionary lookup. The 20240 main
entries sum over i below 30 to all 3360 mainTab cells. Add
the 2880 extra entries by h and column, then compute each
common-height sum before taking the maximum over eight heights.
All 420 results equal rowL, including the 154 entries unused
by the current wire. This replay starts at lit and litE. It
does not validate the main or extra certificates generating
those inequalities. The timing, source and price entries for
W17.FC are unchanged.

## Bin replay from the reference chains

Run python3 -I -B docs/reduction/scripts/FrontBinsReplay2752.py DIR
with the same front.tsv as above. Output SHA256
2b14bcca3ce35e796edb4aa489a5e4b2ff60f323b5819558b004a93080b5c5ef.
This checks the input to the 600 walks in FrontRound2752 on main
at 1c37db3f2. It uses the original definitions at 3ebc95883 and
checks each consumed table blob against the inventory.

The driver replays SieveRef.arcs, minList_eq and stepKey with
multiplicities and cached subcalls. All 29073 keys in the seven
MinimalTable files agree, counting 9727949421136 chains. Applying
SieveBinsRef.fee, eta and the column numbering gives the same
13680 nonzero AggData cells. The 102 gap lists match, including
the explicit exception at size 3 and gap zero.

For each i from 0 through 33 the erasures recursion uses ages
3,4,5 and clips the new length at 128. The driver applies the
original bins formula with truncated subtraction, summing all
erasures d at least g into low zero when eligible. It checks
the entire sparse dictionary, unique key and column indices,
strictly decreasing lows and the 288-bit field condition. All
156588 nonzero cells and 9238224 zero positions agree. The
largest count uses 224 bits. The digest of the sorted nonzero
cells uses five bytes for i,M,eta,low,col followed by 36 bytes
little endian for the count. This is arithmetic evidence on
W17.FC only, with no change to source or timing estimates. No
extra-part menu or kernel proof is established by this check.

## Extra terms and combined reproduction

Run python3 -I -B docs/reduction/scripts/FrontExtraReplay2752.py.
Stdout SHA256 a10955bdbda24e69775fb1f13108b0190d055c4bfb58af6dc5cd52dde9a40b1c.
This follows ShortRef and UpperRef directly at 3ebc95883. It
does not use the grouping, column or menu certificates.

Enumerate the chains of length at most five, testing the final
gap. The 42806 accepted paths give 352211 deletion entries
after the size-three exception. For each of the 84457 full
keys collect the distinct triples of size, gap and mandatory
charge. The implementation uses sets because mxOf takes only
coordinatewise maxima. In particular erasing arcs does not
change which original path supplies the profile. Each key
retains its mult and its fee. For each of the twenty rates
apply smallLoop and levels to the triples, with the levelsTop
stop condition at the last field. Take maxima within the key,
weight, accumulate by i,h,col and only then round with denominator
91 times 26^i. Every one of the 3360 resulting values equals
the corresponding litE lookup. The inner output digest uses
40-byte little-endian values in increasing rate, h, column order.

The companion rerun of FrontRound2752.py at 1c37db3f2 used
the frozen front.tsv plus the historical Gaps, BinsData and
MainR blobs named there. Its stdout SHA256 was
b128ff6b9c20aa4527627cbd6340b51bf4669814bb684e803cf7eebafddeebd4.
Both published word digests match. Thus on these frozen inputs
the bin replay supplies the counts for all 600 main walks,
the direct extra replay supplies every additional term, and
FrontInputs2752 checks the common-height maxima. Finally
FrontConsumer2752 checks the records at 1b6c24256. These are
separate deterministic arithmetic checks, not a proof that
the two revisions import together or that the Lean certificate
has been accepted. This adds evidence to W17.FC without
changing any prices.
