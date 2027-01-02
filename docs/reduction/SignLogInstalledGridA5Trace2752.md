# A5 on the installed image, from a paid selection to a capped visit

This is a transcription plan for the successful-top branch of
BootProof.paths. The interfaces below refer to the traversal snapshot
2a90ec48e and the active cover at 6ec9f6fc9e. Use
SignLogInstalledGridLowerSetup2752 §§1–3 for the lower machine and
SignLogAtRequestTraversal2752 for the block decompositions. The local
strengthenings below are proof obligations, not claims about existing
Lean projections. No probability estimate enters this argument.

## 1. Quantifiers and cuts

Fix sk,m,h, successful top pair P, tree, Returned, OwnerStartup and
Started as in the paid argument of BootProof.paths. Set entry to
tailEntry sk m, mark to the mark of P and v to the actual evaluation
of startup sk m at h. Use Returned.boot and boot_front for the startup
carry. Retain OwnerStartup.span, high and seed. The startup here is
fixed throughout the scan.

Prove SelectedPaths entry tree v h mark. Introduce fs,i,j,old,scan,p,t,
selection and payment in that order. Put r = saltAt entry h i,
a = answer entry h i, T = (program v).S r a, n = 2^25−(i+1),
k = 26−(j+1). Open the proof of ScanAt.launch at this selection. Keep

* scan.attached's decoded state d, the 310-step, 424-cycle decoder
  and AttachedEntry at d,
* ht3_run at d with the actual children and top table, its Output
  and path at w, the HT2 entry,
* initial_request at these witnesses and HasCounts w from
  ht2_counts_word and scan.carry.counts.

Their concatenation gives Steps image t z c w with z ≤ 5833 and
c ≤ 6058. Take d,w,z as the existential witnesses and use ExitLink.steps.
Retain the stored startup data and pad bounds for the later physical
head proof. This avoids a uniqueness lemma in §5 of SignLogAtRequest2752.
The stronger AtRequest ranges over *every* admissible Steps witness.
Exclusion of the HT2 PC in the interior of the canonical path rules out
a shorter witness but does not by itself exclude a longer return.
SelectedPaths.paid consumes exactly the existential version.

## 2. Companion trace on each execution

For a segment starting at s with cut C keep Prefix and TracePrefix
for the same h, C, endpoint u and actual length e, with ordered list Z.
For a permission A retain ∀ q ∈ Z, A q. Equivalently the calls at fuel
e+f are Z followed by the calls from u at fuel f, for every f. Set f=0
for uniqueness of Z at fixed e. Compose at matching endpoints by
substitution and List.mem_append. Charge using separate upper bounds
on e. Weakening an upper bound does not change e or Z.

Open each local path before hiding e. At a source step check C is
false and use the installed fetch. Ordinary instructions contribute
the empty list. A valid hash ECALL with x5=0 contributes the singleton
of its actual input before the answer update. Require the permission
there. At a cut, or the terminal output ECALL with x5=1, the remaining
list is empty at every fuel. Thus once e is within the interpreter
budget the full calls have the proved permission. Do not finish at
resultPC, which need not be a stop. Carry the dispatch or zero return
first. In a repeated loop a PC alone does not specify e.

For A = permitted u verify word zero differs from 3 and every decoded
row is u. All packets below have one block. Their low bytes exclude
3. Expand kindRow in order, with offerWords possible only at byte 4.
Write p = (a₀,b,c,d₃), X = pos p. Use the following checks at **every**
occurrence, including resumed searches and rejected offers.

| phase | packet data before HASH | row |
|---|---|---|
| lower group | PRF byte 1 | none |
| lower mark rounds | circuit byte 0, kind 0, layer below 3 | none |
| first tip, further tip, pair | byte 0, kinds 1,9,2 respectively, saved layer and tree in the header and word one | tree address below |
| judge at index i′ | OfferClass.packet i′ (digit p i′) (upperDigits p i′) payload | addr i′ p |
| ring seed, pair, link and uncached menu chain | word zero 256X+231 | leaf p for ring classes, none for other |
| menu root | byte 0, kind 5, word one modulo 2^48 equal to X | leaf p |
| owner join | byte 0, kind 6, word one X | leaf p |

The tree numbers for layers 2,1,0 are d₃, c+512d₃,
b+1024(c+512d₃). Division with d₃<412, c<512, b<992 gives top d₃,
suffix (c,d₃), branch (b,c,d₃) respectively. For offers use
word0_toNat, classify_packet, offerOf_packet and LogRows.decode.
Keep the digit at the actual parent offset and shifted upper word
from 4320 across each callback. For owner i′=0 use a₀ at 4328 and
X shifted right by 9. X<2^48 by the coordinate bounds, so adjoining
the owner in the high bits of the root or shifting X left eight for
the chain loses no position bits. A cache hit skips the chain.

## 3. Lower stage product

Use the following three instantiations. Each target after the first is
the preceding model selection's returned target, conditional on its
success. The physical coordinate always remains p.

| layer | target | base | chosen | charge to |
|---|---|---|---|---|
| HT2 | 0 | (0,0,0,d₃) | (0,0,c,d₃) | top d₃ |
| HT1 | r3.target | (0,0,c,d₃) | (0,b,c,d₃) | suffix (c,d₃) |
| HT0 | r2.target | (0,b,c,d₃) | p | branch (b,c,d₃) |

At request s keep Request, HasCounts, the physical handoff history,
readTarget and the corresponding base and chosen model starts.
Produce in a single induction

1. the physical Report at t′ with prefix length e, its count table
   and preserved spans, and e + 684·depth p l + 682 ≤ reportSteps l,
2. the two model returns, the common ordered query list and its
   permission from §2, with separate time bounds,
3. MatchReport at this very t′, and the physical success handoff or
   zero exit as appropriate.

Here is where to add the witnesses.

* Keep the four ordinary entry steps. In the leaf builder expose
  the PRF turns by group, and within each batch induct on leaf,
  chain and round. Carry the live triple, prior endpoints, tree,
  leaf and round indices. Execute each mark branch locally. Before
  the next hash reestablish equality of the complete packet including
  its high words, so evaluation by the same h gives equal new live
  triples. Copy the three exported triples, preserve previous slots,
  and iterate. Use the mark-to-hash field checks in the traversal
  note. This proves both the prefix list equality and the shared tri
  input. R1 starting at tri supplies neither builder conclusion.
* Ports and installation are ordinary. Start the traversal charge
  before the first descent at the cut of LowerSetup §1. Run the same
  logical search on the three realizations. In the induction behind
  search_pair use queries on each current configuration. At tip
  unfold tipCallsH in order and apply the tip checks to the first
  and all subsequent packets. At matched apply the pair check to
  pairQuery. Seek, row, resume and stopped add no packets there.
  Use Shape and the stored tree from the common Inputs. Append this
  evidence along trail. Keep the strengthened miss discriminator of
  LowerSetup §2 so the two stop alternatives agree. For two pairwise
  proofs use the same initial configuration and stop on first exit.
* At RootHit the callback lies outside this trail. Pay its HASH,
  apply the upper offer check, feed the identical answer into the
  three control tests and restore the individual frames. A rejection
  that resumes consumes one remaining offer. Induct on that number,
  keeping the new heap, flags, links and cursor. On final exhaustion,
  Full or failed insertion use the real zero exit. On selection keep
  the common records through the chosen coordinate read. Do not
  identify the target read at base with the target at chosen.
* In the success branch the model chosen list is included in the
  base list by equality. Use the selected cells for same_target at
  the physical reveal and the chosen model return. For the universal
  TreePath clause in MatchReport compare at the common stop with
  enough fuel for both paths. The stopped interpreter has one final
  state. On a miss the physical result flag is zero. These are the
  two MatchReport clauses. Keep this particular Report instead of
  asking a separately existential search for an identical t′.
* Finish the base list by through_result on selection or the four
  ordinary stopped_zero steps on failure. Apply clean_tree with the
  indicated base and selected index. In particular record_calls
  charges just the base list. Inclusion is needed for the chosen
  replay in Compare, not a second list of charged requests.

### Timing the same paths

Keep separate block and ordinary accounts. An instruction count is
bounded by their sum here. In search_pair the inequality is
e + L.steps ≤ Lfinal.steps. An unrestricted Books invariant does
not bound Lfinal. Retain actual charges alongside the phase proof,
using the reservation argument in SignLogAtRequestTraversal2752.
For clarity, at a fresh root use C total nonroot capacity, c capacity
of one root child, P the sum over internal nodes of one squared child
capacity, P′ = P − c², R = 2c, M initial offer credit.

* Debit a slot once per reservation, with at most two tip or join
  blocks per slot. Charge entry, saved scan and restarts against
  requests and child returns. Per A reservations there are at most
  4A heads, 2A scans and A bodies apart from the initial root suffix
  and terminal path. The respective fixed costs 18,40,160 give
  312A ≤ 320A. Allow 40 per started search for the suffix. Only
  one unfinished stack or failed insertion can terminate a stage.
* Nonroot cross probes cost four each against the two-child product,
  remembering probes already consumed on a suspended scan. Twin
  probes cost seven each against the triangular sum over deeper
  slots, since appending to n prior records releases n comparisons.
  Each comparison allowance starts at most P′. At the two root
  children use 1280 times free slots plus the sum of 5r′(256−r′)
  over chain lengths r′. Inserting against r′ drops this by
  5+10r′ and pays the unequal edges, with fixed append work in
  the body. Use the actual probe count, not a uniform worst case
  on each insertion. Charge a failed insertion once at termination.
* Telescope across resumed searches. Reserve 300000 for terminal
  overhead and 200000 for setup, with initial descent counted once.
  Thus the traversal allowance including setup is 2C blocks and
  320C + 11P′ + 1280R + 40M + 500000 ordinary. This account
  excludes the separately priced judge callbacks and leaf builder.

| layer | C | P | c | M | ordinary bound | work allowance |
|---|---:|---:|---:|---:|---:|---:|
| HT2 | 101064 | 144058636 | 10988 | 1328199 | 370645132 | 390018868 |
| HT1 | 101520 | 108655362 | 9270 | 1090041 | 350266322 | 374970762 |
| HT0 | 98224 | 162441248 | 11800 | 1100000 | 361353408 | 390672864 |

Now include the priced callbacks in Offers.blocks and Offers.ordinary.
Apply request_room to 4 + leafSteps + those two allowances plus
684·depth + 682. This gives 721000000, 698000000, 674000000
respectively. Check each model execution with its own depth and costs.
The chosen replay is not part of physical time.

## 4. Strengthen the return before projecting Compare

Use middle, bottom, near of type Ready as in choice_pair. At target y
and physical stop u store an existential over the *same* reveal and
following state s′ as in After. Include the suffix prefix, LowerFrame,
Following and readTarget s′ = y. Add HasCounts u, HasCounts s′, and
the accumulated physical PathWire.Stage and Handed evidence, with
the earlier marks, nonce, label, salt and pad bounds of
SignLogAtRequest2752 §5.1. Extend in order by .two, .one, .zero.
The first stage starts at w. Preserve the original decoded d and
HT3 Output throughout. This is a relation on the two arguments of
Ready, so extra witnesses stay inside the relation.

Open compare_report at its construction of compare_of_paths. For a
pass use report_cut and the target equation of §3. Retain the same
u and suffix state when building the strengthened Ready. Recover
the protected path and head spans from Preserved, use handoff_tables
across the reveal and check the advance store at 0x18f8 separately.
For a miss use report_miss and also keep HasCounts at the zero exit
by the unchanged memory of stopped_zero. Use Prefix.finish to identify
the actual treeRun endpoint in **both** cases. Return the following
facts alongside Compare, for the input state x of that treeRun.

* Clean for this stage at y, independent of this stage's result.
* If the stage flag is true then Ready of the returned target and
  (treeRun h x l).1. Use the success inclusion in §3 for the recorded
  selection and the same pass path as Compare.
* If false then HasCounts (treeRun h x l).1.

At HT2 take x=s=w. At each later layer x is the preceding stop and
s is the request furnished by its Ready. Prepend the stored advance
path and compose the frame as in Reports.enter. Avoid projecting
to plain After and trying to recover the handoff history afterwards.

## 5. Owner on the reached branch

Open near to obtain the physical Ring at s with target y. Read
SaltWords r s by HeadTrail.salt.read and the blank third word.
Use selectPhys_some for pick. Follow paid_search with OwnerStartup,
scan, pay, the decoder at d, Ring, pick and SaltWords. On the model
side begin at ownerStart v r a p y and keep the one ordinary jump
to 0x69cc. Retain the model trace through RingRows and menu clear
inside compared_search. On the physical side retain the prior
HeadTrail and its inputs, bounded records, earlier marks and pads
through Ring.seek_inputs. No equality of the two entire memories
is required.

Use InitialPair for the paired owner search. At each seek keep the
common position, control counts, target, digits, live records and
cache readiness. On a miss in the cache include the chain calls at
0x70a4 or 0x7110, then the root packet at the root hash and restore
the position. Keep current links on insertion, flags on a twin and
the entire Done and Resume on rejection. At OwnerEnter include the
actual offer singleton. Apply §2 to the model events. Equal control
branches give simultaneous exhaustion, retry or selection. At a
selection use SavedSlots.typed via the physical head sources on the
left and Prepared.typed on the isolated right. The physical earlier
fields need not be the isolated defaults.

Retain both Prefix witnesses of PairedStop. For Typed on both sides
reserve 84845 after each prefix. For RetryCut lengths k₁,k₂ retain
x2=0x18d0 and LowerFrame on the left and reserve k₁−45 and k₂−45
respectively. Use the owner traversal bounds, counting the model
jump even on the larger side. For either execution

    1 + 807293 + 32881286 + 1249460 + 598000558 + 4000000
      = 636938598 < 700000000.

The last allowance covers the corresponding terminal suffix. In
particular the lazy menu work is already in the seek charge. On the
model side append the opening and pack or the retry cut. These are
ordinary up to the output ECALL at 0x74bc with x5=1, or the stop
at 0x8ce8 or 0x136c. By §2 the residual calls are empty. The final
pure bind adds none. This proves Clean for s0 at leaf p. Apply
PairedStop.choice and the proof of After.choice at this specific
ring, prepending the stored near suffix. Retain the failed physical
endpoint after owner_cut, identified by Issue.owner_result with the
haltRun from the HT0 stop.

### Physical count frame on failure

In addition to LowerFrame carry, from the physical ring onward,

    ∀ x, CountCell x → t′.getMem x = s.getMem x.

This corrects a shortcut in SignLogAtRequest2752 §6.1. OwnerInputs
in SignSaltMenus covers low words, a small interval starting at
0x1900, the 0x70000 region and high memory. It gives no such
equation for the count interval. For each store use CountCell.bounds
to put x in [0x10000,0x40000). Check the aligned word touched,
including for narrow stores. Keep this equation at the concrete
store proof before weakening to the caller's frame.

* Ring packet and low scratch through 0x6210 are below the interval.
  The 0x44000 area and the sibling area at 0x70000 are above it.
* Use OutsideMenu below 0x80000. For SignMenuMiss2752.Safe use
  0x2060 ≤ x.toNat < 0x80000 ≤ menu o = 0x80000 + 8192·o.
  For SignOwnerHeapInsert.Outside take the middle alternative
  0x2060 ≤ x.toNat < 0x101000 before applying Outside.inputs.
  Keep the analogous low-address equations for descriptor and
  indexed head writes.
* For Callback.Away instantiate OwnerOffer.Outside by
  x.toNat < 0x100010, then 0x4060 ≤ x.toNat, x.toNat < 0x42000
  and x ≠ 0x18f8. This handles the callback even on a refusal.
* Transport over the ordinary failure return and owner_cut by the
  store equations there. Compose the pointwise equalities and apply
  allCounts.preserve to the counts at the ring. No count statement
  on the isolated owner, or after successful packing, is needed.

This extra frame still needs a concrete proof for every store family.
An abstract PairedStop giving just the two alternatives cannot
supply it.

## 6. Assembly without assuming visit equality

First work entirely with T, before restricting the visit. Apply §4
at w for top Clean. Under r3 true obtain middle at the actual first
treeRun endpoint and apply §4 for middle Clean at r3.target. Under
r2 true as well obtain bottom at the second endpoint and bottom
Clean at r2.target. Under r1 true as well obtain near at the third
endpoint and use §5 at r1.target. This gives exactly Reached. The
implications refer to successes of the preceding stages only.

Use the Compare projections and owner implications in choice_pair
with the following budgets.

    b3 =       721000000
    b2 = 567 + 698000000
    b1 = 346 + 674000000
    b0 = 359 + 700000000
    b3 + b2 + b1 + b0 + 45 = 2793001317 ≤ 2794000000.

The three advances are 563+4, 342+4 and 358+1. choice_pair gives
success and Agreement. For the remaining ComparedVisit conjunct
split outcome in its evaluation order. For .third take the §4
false case at w. For .second take one true projection then a false
one. For .first take two true projections then a false one. For
.owner take all three true projections then the failed haltRun of
§5. Unfold runPrefix, including Issue.chain in the last case.
These are precisely its four first projections. The count proof
does not rely on an arbitrary endpoint satisfying the same PC.

Return the launch witnesses of §1 with b = 2794000000. The required
inequality is 5833 + b + 5 = 2794005838 ≤ 2839000000. Now apply
SelectedPaths.paid. Only here rewrite by Started.visit_eq using
Reached. Success composes ExitLink with Succeeds. On failure
retry_progress uses Agreement, the count proof and the same Request
to restore Both and Carry. Progress.failure requires the successor
ScanAt with history (p,f)::fs and indices i+1,j+1 only under
Active (i+1) (j+1).

Active i j means j < 15 and i + 2^21·j < 2^25. The scan index i is
absolute. The 26 in the saved Request is a legacy field, never a
new payment budget. The issue_fuel reserve is
471·(2^25−i) + 2839000000·(15−j). A skipped scan uses the first
decrement and a paid transition also releases the second. Use
reserve_room for the boot allowance 4416150000. Supply this paid
argument to BootProof.paths together with the separate successful
top return proof, then physical_cover for CapActualCover. This
implication leaves the top return, traversal refinements and store
checks explicit. It assumes neither a successful owner nor any
distribution on h.
