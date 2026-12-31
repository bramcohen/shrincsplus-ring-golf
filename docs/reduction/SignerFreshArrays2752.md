# Coupling the capped visit to the old price and new failure arrays

The purpose here is to use **one** set of independent words for the
success and failure bounds in §7.8.5.5. The account on the old good
event uses the short profile. A retry may require the longer profile.
The argument is conditional on the installed segment comparisons in
§7.7, including the actual cache and packet rules below. References to
earlier notes and modules use main 9b5586cc3 unless specified.

## Which answers are still free

At a cut as in SignerReplayPrice2752, expose the scan answer and all
earlier stages through the incoming carry. Fix a legal carry and the
current place. Also expose the fixed leaf build for this HT row or
the fixed ring work through row two for the owner. This can be done
before entering the search because these queries do not depend on
its future replies. Retain their cost in the setup term. Partition
by the complete replies, so adaptive inputs give the same product
law on the unread coordinates as fixed inputs.

Index stages from owner 0 through HT2 at 3. At a fresh stage no
previous paid record reached this stage at the current address,
by fresh_unreached or shared_unreached. The address is the full
place at 0 and the successive suffixes at 1, 2 and 3. The following
separations use the installed packet layouts of
Uniform2754WorkerThreeSelection §3, Uniform2754WorkerThreePhysicalMenu
§2 and Uniform2754WorkerThreeFailureScope §2.

* HT tips have low twelve bits 256 or 2304, joins 512. The layer
  and tree index fix the stage and its suffix. The offer has low
  twelve bits 260, 516 or 772 for HT0, HT1 or HT2. Its upper tree
  and marked leaf recover this same suffix. Thus even the callback
  belongs to the row currently being searched. Its target comes
  from the previous stage.
* Owner ring calls have low byte 231 and row 1 or 0, separate from
  rows through 2. Owner tips and higher joins have low twelve bits
  1280 and 1536. The offer has low twelve bits 4. The position
  fields and upper_unique in Uniform2754CallsUpper separate the
  owner blocks, also when an upper stage was shared.
* Setup PRF, chain and common key calls, and the message draw, have
  separate headers from these search calls. The same input data on
  two visits does not by itself establish separation. In particular
  the physical comparison must classify every actual call, including
  the second HT tip and the offer, before using the suffix argument.

Consequently the fresh search words lie outside the transcript.
No claim that the WOTS answers are fresh is needed. They may already
have been read. The argument does not condition on the signature,
the completion of the search or the absence of defects.

## Assignment by ordinal

For each nonroot site provide a full independent word array in output
order at the enlarged capacity. At a double HT tip give each ordinal
a separate first word as well. For the owner include a separate array
for each of eight degrees at every quarter and half site. Finally give
the root N independent offer words. O and N are respectively

| Stage | O | N |
|---|---:|---:|
| Owner | 722181 | 1150000 |
| HT0 | 898520 | 1100000 |
| HT1 | 1090041 | 1090041 |
| HT2 | 1328199 | 1328199 |

On each physical request assign its packet to the following index
before looking at its answer. Use the exchange in SignerPriceCheck2752
through the first obstruction. Hits on saved values have no pair to
exchange. On a repeated destination or packet stop before its answer.
A first observed repeated value or bucket overflow after a new read
includes the deciding word. The remaining physical run always uses
the original hash.

1. At an HT tip j let a be its output count. The nonce is a, at bit
   33. The leaf number is j−2^H on the long band and j+n−2^H on
   the short band. These are disjoint ranges. At HT1 and HT2 the
   second header still carries the nonce and changes the low tag by
   2048. Even equal first words therefore lead to distinct second
   packets. Assign by site, a and first or last call.
2. For owner z, side α and quarter β, assign by site 4z+2α+β,
   nonce below five and degree. For a half use site 2z+α and the
   ordinal in the fixed ordered quarter-pair table, then degree.
   These indices are per site, independent of the interleaving of
   caches. Quarter degree seven has an explicit nonce. Half degree
   seven uses the ordered endpoints of a distinct quarter pair.
   At degrees six through zero the previous endpoint identifies
   its ordinal unless a repeated value already occurred. The
   degree distinguishes unary from binary even on a zero operand
   by Uniform2754CallsAddress.Ring.unique. The cache starts clear,
   stores a nonzero flag even for a zero value and keeps the payload
   until departure. Here the stronger **logical** cache property
   is needed, including distinct slots for live keys. Counting
   hot addresses alone sufficed only for the hard budget.
3. The owner tip at z uses the ordered pair of half endpoints
   selected by its ordinal. The two private joins follow the
   all-matching order of Uniform2754WorkerThreeLowerInputs §3.
   Use respectively 25, 17, 15 halves per side and 616, 274, 211
   tips per owner. The two operands, including their retained high
   bits, determine their indices until a repeat. The tip's word
   one includes z above the low 48 position bits.
4. At every ordinary join a new left entry j sees right indices
   strictly below j. The new right j sees left indices through j.
   This partitions the square by which index is larger, assigning
   ties to the new right. Saving the advanced cursor before leaving
   for the parent or judge preserves this order. At an indexed
   root, appending to the tail and traversing just the matching
   bucket gives the same matching subsequence. On continuing,
   read the saved slot+28 link or finish that partner scan
   as in ReaderIssueBuckets2752 §3. The absence
   of a 257th insertion and of twins suffices for these rules.
   Each ordered pair thus occurs once. Separate sites have separate
   height and local index fields. Distinct retained values within
   each of the two lists make the same-site packets distinct.
   Assign a nonroot word at the next output count. Assign a root
   word at the offer count before the current callback.

For this argument use equality on the low 119 bits as the repeat
test. Every retained value above preserves at least those bits.
A repeated operand due to revisiting an existing entry is harmless
when the other operand differs. The proof only requires unique
ordered pairs of **both** operands at each site.

## Agreement up to each cap

Build the ideal lists from these words, with matching on the stored
residue of the parent. In HT the residue uses the low 120 bits modulo
the actual modulus. A double tip retaining 119 bits has modulus one
at its parent. At the owner use the power-of-two rules of
FSOwnerCoupling §3. Demand an initial segment of the root offers.
Induct on height, then on the successive child reads at a join.
The previous four rules identify the next input and reply. On each
suspension the child counts and saved next partner remain fixed
until resumption. If every demanded join has enough matches in
its prescribed square, the rectangle reaches the requested count
by its last half-step. A descent requesting a child beyond its
cap before that count is therefore impossible. At the tips the
bound is the nonce or menu limit itself. This excludes first-full
before the promised prefix without any second-list premise.

Project the enlarged arrays to the first old cap at **every** site.
The old square is an initial part of the new alternating order.
When the old lists suffice, the induction just given never touches
a later index through the Oth offer or earlier stop. This remains
true even if an enlarged join will later be short. In particular
no full or overflow handler changes an earlier successful prefix
off the corresponding defects. The physical debit through that
success is setup, the first-list productions, menu fills and offers.
The control steps, directory maintenance and exits add no HASH
under the installed step comparison. The hard bound applies to
every other path.

## Applying the two successful search prices

For HT the ordinal array presentation is precisely the independent
experiment of SignerHTPrice2752. Each nonroot production costs one,
except that a double tip costs two. The charge on an old good success
is bounded by its ideal work including offers. Apply that note for
the three ordinary terms.

For the owner, relate the old arrays to the **function** tape in
Uniform2754CallsSearch. Use spare independent function tables.
Process the old tree bottom up. Assign its five quarter endpoints
to the five nonce inputs, and the other endpoint words at each
site to the successive distinct ordered projected child pairs.
At the root assign the O offers likewise. Stop the assignment at a
shortage or duplicate input. Swapping assigned words with the spare
cells preserves the product by the same inverse replay argument.
At each site the pair is known from the already assigned children,
irrespective of the answer to be placed there. This second coupling
uses only the old array marginal. It imposes no extra factor on the
physical experiment.

Off the defects the projection retaining 120 bits in FSOwnerCoupling
preserves all required match bits. Distinctness on 119 bits prevents
a repeated projection. The old shape then satisfies Goodn. Through
the first issue, each private child demanded at an all-matching join
costs at most eight chain calls, including on its first cold use.
Cache hits add none. Each other child costs one. These are exactly
the weights 8 at the two bottom levels and 1 above in
Uniform2754Owner.ftsWeight. The recurrence for Uniform2754Weighted.work
therefore dominates the count by induction on the requested prefix.
Add the offer count to get needed. For t>0 outputs at a private join with capacity k on each side,
let r(k,t) be the least s ≤ 2k with floor(s²/4) ≥ t, and r(k,0) = 0.
The first pair of each nonempty strip uses its newly supplied index.
Thus with u = r(k,t), the cold fills use at most
8(u + r(5,ceil(u/2)) + r(5,floor(u/2))) calls by FSOwnerCount2752
§2. This uses no prefetch beyond the requested menu pairs.

Take acc to be the screened test at the incoming carry.
Uniform2752DrawCount.screened_card gives the mean required by
Uniform2752StrictGate.OwnerPrice. Use Alias29Scan.bal_rsd for each
modulus through nine bits. The nonnegative good-tape
term E[1_Goodn R^needed] is Weighted.offered by definition. Drop
the other nonnegative term in Uniform2752OwnerTables.ownerPrice.
This gives Sr₀ R^fee with fees 31132, 34612 and 45472. By
Uniform2752StrictCalls.links the fixed 780143, 793974 or 807293
plus 97 and this fee give 811372, 828683 or 852862. No assumption
that the enlarged tape fits the old exceptional exponent was used.

## Joint loss and conditional indicators

On the full arrays count repeats within a single list, including each
intermediate menu degree. At a double HT tip only the last answer
needs testing. The pair counts from scripts/SignerPriceCheck2752.py
are 173341810, 171714530, 172077378 for the three owner widths and
162392136, 108604602, 144008104 for HT0, HT1, HT2. Multiply by 2⁻¹¹⁹.
These fit the repeat allowances in that script. The ordinary owner
shortage estimate follows by dropping the repeat term of
Uniform2754Shortage.bill16, bill32 and bill64. For HT use
Uniform2752Trees.charge_bound and charges_le. At most 255 joins
each cost 1023/2^(e+10), with e = 41, 46, 52. Incomplete residue
blocks add at most 1023·21976·512/2¹¹⁹, below the remaining
(262144−255·1023)/2^(e+10) for all three. Thus the old shortage
allowances are 2⁻³³, 2⁻³⁸ and 2⁻⁴⁴. No independence between joins
is needed. For the extra shortages use Uniform2752CapsRedesign.owner_joins
or ht0_joins on the enlarged arrays. All unchanged lower joins
have already been counted. Both sums are at most 1/8192.

Finally apply the two-child bucket bound and refusal calculation of
SignerPriceCheck2752. With all nondraw arrays fixed the N assigned
offer words are independent in the ideal experiment. For a legal
target the screened success rate is x and the refusal fraction at
a hit is at most q. Count fourteen initial refusals once, ignoring
nonhits. If the old prefix is available but the new one is short,
failure without those refusals needs no issue in O trials. Its joint
mass is bounded by (1−x)^O/8192. Otherwise use N trials. In both
cases the conditional mean of the failure indicator times R^cost
is bounded by the hard factor times the resulting mass bound.
For success use the ordinary terms just proved and add the hard
factor times the old exceptional mass, including overflow and an
old miss. These are the A_k and f_k used by SignerReplayPrice2752.

The inference is fibrewise for each permitted history. It relies on
the installed packet, cache, cursor, charge, carry and judge rules
listed above. In particular an implementation that consulted a future
word while choosing its address, reset a live cache flag or skipped
a matching partner would require a new argument. The price proof
does not by itself verify those machine invariants.

## Closing the signing moment on one sample

Fix sk. Take a finite D containing the union of the lifted tree
footprint, every lifted signing footprint for this secret and every
message, and the finite packet domains used above. Include the joint
lost/sign footprints too if using this sample for earlyMass. There
are finitely many messages, sites, stages, inputs of each packet
constructor and possible words. Include all possible branches of a
query constructor before drawing the table. Spare arrays used in the
proof are auxiliary independent products and may be averaged out.
They do not enlarge the actual trace's sample, which is exactly
Message × (D → BitVec 256) in SignLogCapMomentAverage2752 at d4afffb0a.

Use the four fields of SetupTrace from SignerCensusEstimates2752,
the physical account comparisons above and SignerReplayPrice2752,
and the upward-rounded Sheet of SignerPriceCheck2752. The average
of the terminal quote dominates the actual sign moment on this
sample by terminal and dominates. Apply SignLogCapMomentSteps2752.scans
at 2²⁵. A stopped start contributes just its incurred price. A live
start has level zero and V₀ ≤ 20324. In either case the initial quote
is at most R^(treeCost+1) · 20324. The tree and later charge need
not be independent. SignLogCapMoment2752.tree_rate on this same D
uses the keygen path, fit, cover and key moment from §7.2. Hence the
mean is at most R^395260 · R · 20324 ≤ 2¹⁶ by full_room. This is
exactly the input of Price.average. If carrying the sharper V₀
from the script the conditional estimate is 65517.501596.

Apply AverageSign.direct in SignAverageMoment to pass to the uniform
message and random oracle. The signing component of compressionBudgets_iff
then follows by signMoment_le_direct as in honest_fields_of_average.
This last step handles a possible unreached signer and does not
postulate an independent keygen oracle. The proof is for each fixed
secret. The separate earlyMass comparison and all release measurements
are outside this implication.
