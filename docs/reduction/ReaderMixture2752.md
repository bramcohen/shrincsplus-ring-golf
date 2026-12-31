# One sampling law for the 2,752-byte reader

## 1. Statement

Fix a player, budget and the enlarged finite query domain D of
[ReaderAssembly](ReaderAssembly2752.md). Use its normalized rows and
the physical records below. There is a finite joint draw with

1. source K of law λ = avgKeys nu (Experiment.original D), with
   the four source decisions recoverable from the exposed record,
2. the readout law of its comparison at every supported usable K,
3. destination of the installed trial law jointly with the secret,
   raw coefficient table and player coins, including all coordinates
   of the honest test.

On a usable draw the destination agrees with the service at each
first public read of a free cell. At other uncached reads on a
common prefix a disagreement implies one of the deep, seed,
quarter, middle and upper input tests hits. No path success or estimate of those events enters the
sampling claim. This is a paper result using the cited local record
and service rules, at main `93d9b0f6d`.

**Scope of the exchange.** In [ReaderExchange §2](ReaderExchange2752.md)
replace fams3 by the four families of §4 below throughout the full
reader application. The lower specialization
[coupled_full](../../src/Uniform2752CoupledRest.lean) uses a fixed
background reply at every ordinary non-gate. That specialization
alone misses upper chain reads whose answer depends on releases.
Use [coupled_gate](../../src/Uniform2752CoupledGate.lean) with the
extra family, keeping the framed message replies in the background.
The schedule, decoder, history and first-read events must all use
this same extension.

## 2. Two coordinate systems for one initial table

Write B=2^256. First draw the secret uniformly, ρ from nu and the
player coins independently. At fixed secret and ρ use the following
successive kernels. Include all packet classes discussed below in D,
enlarging it before any sampling. On the source keep independent
originals even at coordinates that will be overwritten. The physical
table before exchange is T.

**Chain steps.** For each chain class draw one full word and an
ordered array of independent full words on its complement. In y,
the ordinary source assignment, put the first word at the fixed
distinguished query and the array in order elsewhere. In T use
the true packet and its ordered complement. In leaf, column and
step order the true packet is determined by the coefficients and
earlier classes. Thus the physical map is triangular. For either
table any specified assignment on a class of size m has conditional
probability B^(−m). It also determines the same full chain reply
under the respective extraction. This includes the final reply.
See [UpperLaw §2](Uniform2754WorkerThreeUpperLaw.md).

**Upper blocks.** At fixed endpoints, process HT3 then its
descendants. At each enabled input form the distinct successful
projections r of UpperLaw §3. An intersection gives agreement on
every common request, hence the same projected history by §3.2.
Use each cylinder once. Complete by singletons, also using only
singletons when disabled. In a block of size m, a projection fixing
h words has mass B^(−h). Conditional free completion contributes
B^(h−m) to any particular extension. Each assignment therefore
has mass B^(−m). The same block is used for both tables. The
child input and enablement use only the atom. Prescribe merge
and the two repeat calls in order using the selected top pair
or the zero pair, each with a fresh full reply. The three disjoint
header classes give the same triangular calculation as for a
chain. These are the [key packets](../../src/Alias29PkQueries.lean).

**Deep cells.** Use every valid location with siteOK true as in
[PlayerGuards §1](PlayerGuards2752.md), also at unused positions.
In descending row and degree order, each prescribed cell has its
operands already determined. Its location identifies a disjoint
class by [DeepRead §2.2](Uniform2754WorkerThreeDeepRead.md). Draw
the projected label U and a table of uniform representatives D_l
for each nonempty fibre, independently of U. A particular word
in a fibre of size r occurs at this cell with probability

    (r/B) · (1/r) = 1/B.

Fill the remaining cells independently. Use these words in both
tables. The same calculation covers seed cells at the true
operands. Added locations have no effect on physical descendants
because a physical site uses only physical children.

**Owner blocks.** At fixed higher data and deep bank use the
enlarged disjoint blocks of [PhysicalMenu §§2–3](Uniform2754WorkerThreePhysicalMenu.md).
For each p start with the partition of the **uniform normalized**
block by its actual status and activity, including inactive
successes. Within that branch use the conditional record law.
The following counts explain why this gives the full block law.

* In an active record retain the symbolic chronology, fixed labels,
  whole nonchain answers and selected indices. For each variable
  label exclude the other examined labels at that site and degree.
  Given the variable values the prescribed cells are distinct after
  merging repeated nonchain requests. On a unary request the source
  labels at different indices differ. At a half pair at least one
  quarter index differs. At a quarter pair the nonce distinguishes
  the cells. Induction over the chronology recovers the record
  from the prescriptions. Half zeros are fixed and hence the root,
  join and draw packets are unchanged. No unexamined cell is tested.
  With label law ν, the unrestricted joint weight of record and
  variables is the product of ν over all its prescribed chain
  outputs times B^(−b) for b distinct other replies. Each prescribed
  chain output is lifted uniformly in its fibre. This gives B^(-1)
  per full chain reply. Free cells also cost B^(-1) each.
* In an inactive record fix every word except the non-genuine
  degree-seven quarter pairs. The isolated call can use only the
  five genuine pairs at each site. The other pairs remain a full
  product even conditional on the status. Equivalently, draw the
  fixed restriction with its true branch probability and fill the
  unused pairs independently.

For any specified assignment its status, record and examined
labels are recovered uniquely. Multiplying the branch probability
by the conditional record and label probabilities restores their
unrestricted weight. The factors above then give B^(−m) on a
block of size m. This holds for every fixed higher input. On y
leave the block normalized. On T use the [change of base](Uniform2754WorkerThreeRebase.md)
sending the genuine zero-base pairs to the actual row-two operands
and permuting the complement. At fixed bank this preserves B^(−m).
In particular a free physical address need not be a free normalized
address with the same index.

**Remaining coordinates.** On the source assign independent words
to all remaining coordinates, including coefficient originals,
message and salt placeholders. On T use the installed coefficient
entries, independent extension entries at other indexed positions,
and the common background elsewhere except for messages and salt
seeds. Use independent background words also for the public reply
at every candidate seed form outside the deep decoder. At a
non-genuine such address this is the actual table word. At a
genuine address the public rule does not inspect the secret.
The two installations are on genuine forms by
[CoupledInstall](../../src/Uniform2752CoupledInstall.lean).
In particular extending the coefficient array beyond the installed
indices merely replaces independent uniforms at distinct addresses
by independent uniforms.

Multiplying the successive conditional probabilities gives

    Pr[K=(ρ,sk,y)] = nu(ρ) / (|SecretKey| B^|D|).

At fixed secret, ρ and coins the analogous physical calculation
gives the installed law on the coordinates so far. Both calculations
use the actual conditional partition probabilities. No independence
of the two resulting tables is asserted.

## 3. Two orders of conditioning

Use the exposed record of UpperLaw §5.1. On a successful upper
atom no zero witness can agree on the whole block by the
common-request argument. On a singleton the answer is determined.
The owner status gives its decision. This is exactly keep for the
decision vector in ReaderAssembly §3. The mask, decoder and carry
are consequently fixed without using any unprescribed completion.

Include the high 164 salt bits per message and let z denote all
preparations through §2, including the source completions and
player coins. At a supported usable k take the auxiliary tag
(z,i) with conditional weight

    1[K(z)=k] Pr[z] Pr[selector=i | decoder(z)] / λ(k).

Then sample independent starts, the option table and fair tape
as in [ReaderComparison](ReaderComparison2752.md). This is the
conditional tables experiment by construction. The projection
and terminal identity of [ReaderService §§2–5](ReaderService2752.md)
therefore give the quoted readout, with the four initial fees
and the suffix fee even on a signal. The service reads only its
prescribed projection of the tag.

Now multiply by λ(k) and sum over k. The denominator cancels.
At fixed preparation, averaging the selector and options gives
uniform full message answers by [raw_ev](../../src/Uniform2754TransportBottomDriverOuterRawLaw.lean)
applied to each assignment indicator. On support these answers
decode to the sampled options. Independent 92-bit starts combine
with the high bits to restore full salt words. On unusable keys
take independent uniform physical messages and starts directly.
The two cases give the same message law before the choice is
averaged out. Thus T has the full installed marginal jointly with
secret, ρ and coins. This order matters because a fixed tag can
already contain the old free words.

## 4. The free set used by the full service

Use the deep rule with all sites of §2. In the suffix specialize
message options and openings as in ReaderService §2. Annotate the
issue history from that opening function, and compute availability
from the annotated processed tickets. Use the same total history
conventions as the reader. Here is an explicit choice for the list
of families in coupled_gate.

1. Use [quarter](../../src/Uniform2752CoupledQuarter.lean) on the five
   degree-seven nonce classes at each actual quarter site, allowing
   all operands. The two zeros are the actual child degree-zero
   locations. pnonce means examined for active records and is
   always true for these five nonces on inactive records. The word
   is the full prescribed reply. Use the missing-child test on
   both branches.
2. Use [middle](../../src/Uniform2752CoupledMiddle.lean) on active
   ordinary unaries and nonce-zero half pairs at actual sites.
   Candidates at that site and degree are the distinct examined
   requests in the record, with symbolic input labels and lifted
   full replies. For a unary use its unique selected next-degree
   variable, if present. For a half use the two selected quarter
   zeros. A variable input at that location can only be the
   corresponding selection (VarSel). Every other examined quarter
   zero is in that side's exclusion set (FixedIn). The selected
   value avoids that set (ValOut). The distinctness argument of §2
   gives UniqueM. Use no candidates for other formats. A dummy
   unselected index with empty exclusion set can totalize unused
   projections. The service skips candidates with hidden inputs
   before using their values. A matched selected output is already
   released by the corresponding closure rule. The hidden-input
   event is the single test of PhysicalMenu §4.2.
3. Use [recorded](../../src/Uniform2752CoupledRest.lean) for the
   rest of the owner blocks, excluding the first two families.
   On an inactive record every remaining cell is fixed. On an
   active record use the recorded whole replies and leave the
   complement free. The three families are disjoint by formation.
4. Use a family on the disjoint union of upper chain classes,
   upper tree and judge blocks and key classes. Take the cell type
   to be this finite subtype of queries, encoding by inclusion,
   decoding by membership. For nonchain cells use prescribed
   exactly on the fixed part of §2, respond with that full reply
   there and none elsewhere, and set Hit false. For a chain class
   use prescribed exactly at the **physical** packet. Its word is
   the corresponding full reply. Follow [IssuedLeaves §3.2](Uniform2754WorkerThreeIssuedLeaves.md).
   When the live input is unavailable give none unconditionally.
   Otherwise compare the whole packet and give the prescribed reply
   only on equality. Define Hit to be unavailability and equality
   of the submitted live operand with the actual live label,
   independently of the other operands.

For the fourth family free_law holds on every history. On a
prescribed chain packet, failure to give its word implies the
unavailable case, and the packet already has the correct live
operand. This proves presc_law. The corresponding OtherEvent is
exactly a first uncached upper input hit. It adds no new kind of
charge beyond the existing upper count A. In particular deciding
to return none never tests a hidden operand.

Here are the remaining gate hypotheses.

* The ring and owner cases satisfy [shape_disj](../../src/Uniform2752CoupledDisj.lean).
  The recorded part consists of ring rows 0 and 1, owner kinds
  5 and 6 and layer-zero judge packets. The upper family uses
  low byte zero or four, with disjoint kinds, layers and key
  headers by [PacketClassifier](../../src/Uniform2752PacketClassifier.lean)
  and UpperLaw §§2–3. No family overlaps a form or deep cell.
  Thus GateDisj holds and gateAt has only one possible family.
* At deep prescriptions T has the lifted word. At a quarter
  prescription, a matching middle candidate or a fixed recorded
  cell the placed word is the one used in §2. This supplies the
  pointwise requirements of [CoupledTables](../../src/Uniform2752CoupledTables.lean).
  At a prescribed upper cell the same holds by its physical
  placement. Hence Prescribed and TableWord hold.
* Outside the families and deep cells use the fixed message
  answers on frames and background elsewhere. On non-genuine
  forms this agrees with T. This supplies Background and BgForm.
  Give defaults outside D consistently on both sides, including
  the background on unused ordinary addresses.

With this list G use N₀ = Ndeep ∪ N1(G) and N = Nfree N₀ sk.
The deep part contains seed cells and cells with non-genuine
operands. Filtering out Gen removes every prescribed seed, and
can remove additional candidates matching the secret half. The
other three types of free words are the owner complements, the
upper chain complements and the unspecified entries of the upper
records and key stages. Thus N is contained in the product of
free physical coordinates from §2.

## 5. Exchange and conclusion

Partition by the data just used to determine N, including the
physical placements, record names, fixed words, retained values,
lifts, secret, ρ and player coins. For the owner variables this
includes the realized labels and full replies at examined
addresses, excluding all unused completions. Keep the selector,
options and salt words. Their kernel is constant on the remaining
completions by §3. Condition also on any unused free coordinates
outside N. Omit the old words w on N, their normalized copies,
the full source key, and the realized service history.

The conditional law of w is uniform on all assignments on N.
Indeed the cylinder argument, triangular complements and owner
coordinate permutation in §2 give a product law on the larger
free set with the placement fixed. After fixing the other
coordinates each assignment on N has exactly one extension in
that fibre. Unused source placeholders independent of this
product can be summed out. In particular neither the size of the
free set nor the chosen decoder reweights w.

Fix also the four-word prefix of the tape. On usable draws the
remaining tape e of length Q−6 is independent uniform. By
ReaderService §3, its time i is the reader time 4+i including
repeats, sign padding and verifier steps. The fixed query at the
four initial reads has low byte 255, lies outside N and has the
same background reply on its first suffix occurrence. The
[adaptive schedule](../../src/Uniform2752CoupledService.lean) at
time i is the first public read address in N or empty. The query
and cache use the strict prefix of e. No private operation needs w.
Indeed selected upper paths use recorded words, released chain
values use prescribed words, and the owner and deep payloads
use the records and available labels. A free reply always takes
the current tape word. This gives the same schedule with the
[withTape convention](../../src/Uniform2752CoupledSchema.lean).
Each address occurs at most once.

Swap w at each scheduled address with e at its time. To invert,
recover e in chronological order. The recovered prefix determines
the schedule entry. On a swap read the new table there, otherwise
read the spare tape. Then recover the old table at swapped cells
from the spare tape and elsewhere from the new table. This is
a bijection on the fibre. Use the identity on unusable draws.
Consequently the destination preserves the entire pre-exchange
installed marginal jointly with the fixed parameters, after
discarding the spare tape. The public run still uses the original
tape. A free first read therefore agrees with the destination.

For an uncached ask on a common prefix, first separate Gen.
Otherwise [Coupled](../../src/Uniform2752PlayerPathCases.lean)
from coupled_gate gives agreement unless there is a deep test
hit or one of the quarter, middle and upper hits. A fixed
nonchain reply has no hit. Cached answers need only agreement
at the first read. This proves §1. One may now test honest
success on the destination. Conditioning on it before the swap
would invalidate the argument.

The claim concerns the two marginals and first-read comparison.
It does not give an installed marginal conditional on K, or the
probability of any of the input or path events.
