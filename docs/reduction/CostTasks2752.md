# Certificate transcription cards

Baseline `1803e617e`. These are independent pilots unless a card names
a predecessor. Each card gives an old → new implementation and a **Keep**
line specifying the old and new public type together. Substitute the
actual module parameters in every schema. Retain all existing names,
universes, binders, bounds and numeric RHSs of public theorems. Change
only proof bodies and internal witnesses. New lemmas have no old counterpart.
Keep a per-card helper module in the same namespace as the specification.
Do not edit the specification to make a new test pass.

## Replay and handoff for every card

Read the named section of [A](ReaderCostAudit2752.md),
[R](ReaderCostRemainder2752.md) or [T](ReaderTime2752.md) for its proof.
Paths below omit `src/` and `.lean`. Use the following counter commands
on a clean baseline checkout with the ranked closure TSV and original
excluded source directory supplied by the lead. These inputs are private.
Check stdout against the SHA-256 in the corresponding note. The commands
count opportunities, they do not validate a new theorem.

```sh
python3 -I -B tools/reader_cost_audit.py "$TSV" "$EXCLUDED"
python3 -I -B tools/reader_cost_remainder.py "$TSV" "$EXCLUDED"
python3 -I -B tools/reader_time.py "$TSV"
```

A **Check** line selects those commands by letter and names queue
targets. For tracked-only cards run the following in the worker checkout, using the expanded pilot lists from [cost_targets.py](../../tools/cost_targets.py).
Set CARD to the card ID. The zsh array includes helpers and consumers. Submit separate jobs for successive commits. Use the worker
queue path from onboarding.

```sh
python3 -I -B tools/replay_notes.py --check
git diff --check
MODULES=("${(@f)$(python3 -I -B tools/cost_targets.py "$CARD")}")
python3 -I -B "$BUILDQ/submit.py" "$NAME" "$PWD" "$(git rev-parse HEAD)" "$LABEL" "${MODULES[@]}"
```

Include `#print axioms` for each delivered theorem. Report the commit,
target list and job immediately, move to the next assigned card and
report the queue results when delivered. Record seconds and peak memory
for producer and consumer together. All Lean checks go through the queue.
No generated tables in commits. For an excluded input commit the source
generator and output SHA-256, coordinate staging with the lead and submit
the staged targets. Use a separate generator `generators/Cost<ID>.py`
per such card taking original and output directories as positional
arguments. Read inputs without modifying them. For a generator chain
feed the predecessor's output into the next pass. Preserve unmatched
files. Assert the inventory counts before publishing a full run.

Use the baseline closure_modules.tsv (SHA-256
`585c04f2b5b4d91e28d2d160604e2ab4a4d963dece21ab42336d1d77a002fafa`)
and the matching excluded-src inventory. Register every new tracked
module in lakefile.toml globs, deleting retired names. Use the same
options as its neighbors. Excluded job inputs are outside those globs.

For F1..F4, B1, B2 and B4 the ordinary submit command cannot carry
a replacement for an excluded input. Run the following after implementing
the card generator. STAGE is a new empty private directory per pilot.
The generator takes the extra manifest as the third argument and emits
only those modules, using the two-character card prefix as its name.
This command generates the pilot, unlike the counters above.

```sh
mkdir "$STAGE"
python3 -I -B tools/cost_targets.py "$CARD" --stage > "$STAGE/modules"
python3 -I -B "generators/Cost${CARD[1,2]}.py" "$EXCLUDED" "$STAGE" "$STAGE/modules"
python3 -I -B tools/cost_targets.py "$CARD" > "$STAGE/targets"
sed 's/^/import /' "$STAGE/targets" > "$STAGE/CostPilotProbe.lean"
(cd "$STAGE" && LC_ALL=C shasum -a 256 *.lean > SHA256SUMS)
```

Check the emitted basenames against modules plus CostPilotProbe.
Commit the generator, tracked source changes and digest manifest only.
Send primary the full SHA, card, private stage location, targets and
hashes for a primary-only src_dir queue job at that SHA. The queue
copies those Lean files into the job, refreshes tracked names from
the commit and resolves untouched exclusions via its ordinary extra
source directories. Never put a tracked replacement in the overlay.
The probe imports every target explicitly. Do not label a normal
worker probe against old exclusions as a pilot result.

Start with each stated pilot. Full counts below are for the inventory,
not pilot savings or promised elapsed times. Do not add alternative or
overlapping reductions. One owner integrates changes per generated
family. Keep existing slice boundaries except where explicitly changed.

## Assignment order

| Track | First assignments | Later assignments |
| --- | --- | --- |
| Product | P1 and P2 | P1 → P4, P2 → P3, P3 and P4 → P5 → P6 |
| Load | L1, L3 and L4 | L1 → L2, L4 → L5 |
| Fusion | F1 and F2 pilots | apply F1 before F2 for combined replay |
| Rim | F3 and F4 | independent |
| Paired | B1, B2 pilot, B3 and B4 | apply B1 before B2 for combined replay |

For the first round keep pilot edits in the named modules. Integrate
the generator passes after those checks. L3 owns the legacy hits on
dates 8..10. Apply L4/L5 only on misses there. L2 rewrites coefficient
formation before L4 consumes the resulting multiplier.

## Product cells

Let P mean `Uniform2752FinalPProduct`, C mean `PCell12_16` with P
expanded, and S mean stateBankCell = stateByRank9. New helper suffixes
below follow P. Read PCellCommon and PCellCommonV2. Use the 37 StepG
labels in T for expansion, excluding cap below 9. Patch the pilot files
first. For rollout put the matching transformation in
`generators/CompactCell.py` for steps and `generators/CandidateProductCells.py`
for Defs. Serialize integration in card order. All step cards keep

    step_block_j : checkRange 0 2002
      (checkStepAt q u 9 rad quota S sharedEBank panelOnes panelMask j
        bank_j bank_(j+1)) = true
    wf_ok_all (j : ℕ) (hj : j ≤ 11) :
      checkRange 0 2002 (checkWellFormedAt q S j (bankAt j)) = true
    guard_ok : checkRange 0 2002 (checkGuardAt q S gBankQ bank11) = true
    receipt12_16 : Receipt 12 V12_16 (roundOffers Oe12_16) G12_16

Here bank_j, rad, quota, bankAt and gBankQ denote the cell's exact
existing names. The receipt lives in CData. Keep its scalar assumptions.

### P1 · Share metadata

**Depends** on none. **Files** PCellMeta (new), CStepD, then all
StepA..F files containing cMeta_ok. Import PEBankDefs in the helper.
**Replace** each enumerated metadata proof by congruence from one of
seven shared range theorems. Prove, given 9≤q, u=16∨u=32, j≤10,

    ∀ i, checkContractMeta q u 9 j S E i =
         checkContractMeta 9 u' 9 j' S E i

for arbitrary S,E. Use j'=j except 3..7→3 and 8..9→8, u'=16
except j=1 and u=32. Split dates, simplify the two minima, active core,
shape and successor support, then apply funext. Enumerate the seven
representatives once with stateByRank9 and sharedEBank.
**Keep** `cMeta_ok_j : checkRange 0 6006 (checkContractMeta q u 9 j S sharedEBank) = true`.
**Check** R, CStepD and CData. 407 range tests → 7, saving 2,402,400
positions.

### P2 · End padding and packed comparison

**Depends** on none. **Files** PCellCompare (new), CStepG. **Replace**
72 padding checks by ranges 0..3 and 52..71. For k=4..51 unfold
pairLane at k−3 and use k−3+3=k. For monotonicity set X to fields
4..51 and Y to 3..50, both rebased to zero. With H the repeated bit
143 of each of 48 fields, hZ=Z AND H and lZ=Z−hZ, define

    L = (H+lY−lX) AND H
    cmp X Y = decide (((hY AND (H XOR hX)) OR ((H XOR (hX XOR hY)) AND L)) = H)

Prove for X,Y<2^(144*48) that cmp X Y=true iff every field of X is
≤ the corresponding field of Y. Use R's final field argument.
For comparison zero rewrite field 3 to top by the low padding
check. Define fastWF by these changes alone. **Keep** wf_ok_all by proving
`fastWF q S j b i = true → checkWellFormedAt q S j b i = true`
and lifting via checkRange_zero and checkRange_of_forall.
**Check** A and R, CStepG and CData. 23,809,056 reflexive comparisons
removed before P6. After P6 use fastWF on date 11 and fallback only.

### P3 · Guard representatives

**Depends** on P2 for StepG integration. **Files** PGuardQ12 (new),
CDefs, CStepG and their 12_32 counterparts. Import PGBankQ12Defs and PCellCompare in PGuardQ12, using stateByRank9
directly. Keep it independent of both cell Defs modules. **Replace** two date-11
buildGuardBank candidates by one per q, retaining both aliases. Set
ρ(k,x,y,h,w)=(k,x+y,0,h,w). At each supported rank i check the pair
equals that at r=Mix.rank 9 (ρ(getState S i)). Prove guardNumWith
and guardDen unchanged by ρ by Nat.sub_sub. Use rank_state_inv,
support of ρ and the checked pair equality to prove

    checkGuardAt q S g b r = true → checkGuardAt q S g b i = true

under these hypotheses. Transport WF similarly. Enumerate the supported
y=0 ranks once per q. In PGuardQ12 define shared11 by the existing evaluated buildGuardBank
expression with q=12, capN=9, stateByRank9 and gBankQ12. Prove
`wf11 : checkRange 0 2002 (checkWellFormedAt 12 stateByRank9 11 shared11) = true`
and `guard11 : checkRange 0 2002 (checkGuardAt 12 stateByRank9 gBankQ12 shared11) = true`.
Defs imports PGuardQ12 and defines bank11 as shared11. StepG imports
Defs and uses these proofs by definitional equality. On unsupported
ranks both tests return true by unfolding.
**Keep** guard_ok and wf_ok_all at 11 and the
existing gBankQ equality. **Check** A, both StepG and Data modules.
3,627,813 guard lanes → 664,734 plus rank and pair checks.

### P4 · Check only demanded addresses

**Depends** on P1. **Files** PCellSlots (new), CStepB1, B1b, B2a, B2
with the same CStep prefix. **Replace** dense contract equality by the
following check, retaining the original candidate recurrence in Defs.
Enumerate supported rows in rank order, collect their rawOffers terms,
sort and deduplicate contractIdx addresses. Build a vector of
(address,contractLeaf … address) and a directory mapping address to
slot. Check every stored pair against its own address. For every term
require checkTermFastOk, in-bounds directory and slot reads and exact
address match. Missing entries fail. Prove for ro=rawOffers … j s

    ∀ tm ∈ ro.2, get (addr tm) = contractLeaf … (addr tm)

where addr is contractIdx with s.k,s.x,s.y and the first four term
components. Induct as in termsAccFast_eq_termsAcc and copy the proof
of checkStepFast_to_checkStep with this law replacing hcBank.
Cache ro at (k,x+y,0,h,w) within a date and cell, proving equality
by Nat.sub_sub. Never collapse x,y in addr.
Define slots as List (ℕ × (ℕ × ℕ)) sorted by address, directory
as List ℕ of length 32768, sentinel slots.length. Use getD with
that sentinel, and getElem? for the slot. The validator tests directory
length, every slot address <32768 and its pair by equality with
cLeaf_3 address. Give StepB1, B1b, B2a, B2 the four consecutive
half-open intervals [⌊i*n/4⌋,⌊(i+1)*n/4⌋) for n=slots.length,
i=0..3. Split each interval into successive groups of at most 128
with checkRange_join. Retain the existing rank slices in B2.
For every s and tm, with slots validated and
`lookup dir slots (addr s tm) = some p`, prove
`p = cLeaf_3 (addr s tm)` by extracting the slot check at the
successful index. Here lookup returns none on an out-of-bounds
read or wrong address. An unsupported rank returns true before
lookup. A failed term lookup returns false.

Move the original dense definitions cLeaf_3, cBank_3, cN_3, cE_3
and the 192 public cSub_eq_3_0..191 declarations verbatim to
CDenseCompat importing CDefs and PCellCompact. Use a fresh name
slotLeaf for cLeaf_3 in the new path. Retire the private dense
192..255 proofs and dense assembly in B2. Keep the original public
names in the same namespace in DenseCompat. Queue P4compat separately
and never import it in the measured path.
**Keep** step_block_3. **Check** T, CStepB2 and CData. Full rollout
1,217,569 active leaves → 943,863, 421,985 offers lists → 136,271.

### P5 · Convolve shared shifts

**Depends** on P4 for slots and P3 for the date-11 base. **Files**
PCellConvolution (new), PEBankDefs companion PEdgeWeights (new),
same CStepB files as P4. **Replace** each slot's independent edgesAcc
by one result per core excluding shift. Certify per shared edge
`W = ∑ (r,w) in e.shifts, w*B^(19-r)`, B=2^144. Use the convolution
for four or more shifts and the ordinary 51-field loop otherwise.
Given metadata, successor WF and scalar total A<B, prove for s<4

    edgesAcc 9 next panelOnes panelMask k x y m older s edges =
      (A, (Y / B^s) % B^48)

where Y sums the products `((P%B^72)*W/B^19)%B^51` for successor
panels P plus the repeated flat contribution. Use T's all-degree
bound including discarded digits. Fall back on scalar failure.
Use flatW*T*rep144 51 inside Y. For short lists sum each
w times the 51-digit window of P starting at r, then extract each
requested s. On A≥B compute the old 48-digit edgesAcc separately
at each requested shift. For the pilot StepB1 imports StepG and uses
`wf_ok_all 4 (by decide)`. The generic convolution helper imports
PCellCommon, never StepG. P6 replaces this
dependency with independent successor WF. **Keep** step_block_3.
**Check** T, CDefs, CStepB2 and CData. 810,226 cores and 6,088,371
mixed-width products versus 101,409,860 original shift terms.

### P6 · Derive WF during rounding

**Depends** on P2,P3,P4,P5. **Files** PCellRound (new), CStepF,
CStepF1, CStepG, CData. **Replace** separate date-10 WF and step
inequalities by pair equality to the rounding expression copied from
buildStepBankFast. First move the date-11 proofs to PGuardQ12.
Require support, term checks, proved accumulator equality, successor
WF and ap.1+2^68−1<R144. Prove equality to the rounded pair implies

    checkStepAt q u 9 rad quota S sharedEBank panelOnes panelMask j cur next i = true ∧
    checkWellFormedAt q S j cur i = true

using T's descending-date proof. On guard failure check both original
predicates. **Keep** step_block_10 and wf_ok_all by projections.
**Check** T, CStepF, CStepG and CData. Roll out in descending date order
with no step importing the aggregate StepG. Name the per-cell theorem
`wf_j : checkRange 0 2002 (checkWellFormedAt q S j bank_j) = true`
with literal date suffix. F1 imports Defs for wf11, F publishes wf_10.
Then E publishes 9, E1 publishes 8, D publishes 7, D1 publishes 6,
C publishes 5, C1 publishes 4, B2 publishes 3, A publishes 2,1,0
in that order. Each first slice imports the preceding publisher,
in particular B1 imports C1 instead of StepG. StepG imports the
publishers to assemble wf_ok_all, Data imports StepG. At unsupported
ranks unfold both predicates. On failed numeric guards or pair mismatch
use checkStepAt and checkWellFormedAt directly. Invalid metadata or
address certificates fail validation. Replaces 421,985 WF rows
and 20,255,280 inequalities when guards pass. Do not add P2's savings.

## Load

L means `Uniform2754Load21`. Use dates j=10−d for depth d+1.
All cards keep the named `qN : Tree.test aN tN = true` for N=1..10,
including the corresponding subtree statements. Keep Join.result in
each width namespace with both original finishAt literals, and Sizes.sizeAll
with the existing Early.safe and singleSafe conjunctions. Never change
Tree.read's miss branch. Prefix new helper modules by Uniform2754.
Use Recover.groupDebt in Uniform2754Recover, hence edge (max 8 j).

### L1 · Host coefficient cache

**Depends** on none. **Files** Uniform2754Host, new LoadPoly helper
with the above prefix. **Replace** quickStep's poly calls only inside
Suggest.eval at u=16, q=16..21, j=1..10 and the enumerated keys.
Cache by (n,y,z,ty,tz,p,D) within one eval. Build Y,Z as in A §3
with seven 256-bit fields, masking after every linear factor.
**Keep** the host tree keys, order, fetch offsets and w0, qN, result,
sizeAll. The new candidate coefficient for a+c≤6 is

    ∑ i=0..c, Y[i]*Z[a+c−i]*choose (a+c−i) a.

In Suggest.eval build an immutable key map immediately before
installing F for each j. Fold keys q j decoded with unfoldKey, threading
the map through dates. Use (n,y,z,ty,tz,num 16 j,den 16 j) and store
the pair of packed Y,Z. Capture the resulting map by value in the new
pure F closure with the old U,F. Access field i as
`(word >>> (256*i)) % 2^256`. For a miss, out-of-scope u,q,j, or
a+c>6 call the original poly/coef. Use the map only in the host.
Leave rare and broad unchanged. **Check** A, LA, LStage1, LJoin and
LSizes. 244,200 requests → 16,764 within-load shapes. A checks all
28 low coefficients on 6,214 distinct inputs.

### L2 · Prove the coefficient rewrite

**Depends** on L1 for the helper. **Files** Uniform2754LoadPolyProof
(new), LStage5. **Replace** the checked poly extraction by L1's sum.
Prove `coef (poly n y z ty tz p D) a c =` that sum for ty≤y, tz≤z,
n+y+z≤21, p,D as in L1 and a+c≤6. Expand Y(R^29) Z(R+R^29)
with R=2^720, use degree ≤21 and coefficient sum ≤3841^21<2^256.
Also prove `coef (pair 1 ^ N) a c = choose N c * choose (N-c) a`
for a+c≤N≤21 by multinomial expansion, retaining higher degrees in
rare and broad. Set p=num 16 j and D=den 16 j throughout. Define fastTest f'
by Tree.test f' with f' the rewritten fastAt on valid decoded keys
and f on all misses. Prove f'=f by funext and the coefficient
lemmas, hence fastTest f' t=true → Tree.test f t=true for any t.
**Keep** q5 by replacing every terminal decide proof in LStage5
by this implication on its actual subtree and fast reduction.
Keep Tree.join nodes intact. Do not also import alternative split files.
**Check** A, LStage5, LJoin, LSizes. Replace extraction at exponent
indices up to 609 in the product by two degree-six vectors. This
moves the L1 shortcut into checked evaluation, without another claim
on L1's host count.

### L3 · Reuse legacy hits

**Depends** on none. **Files** Uniform2754LoadReuse (new),
LStage1LL, then LR, RL, RR and Stage2, Stage3. Read Uniform2754Suffix,
Alias29Check21A..D and LDefs. **Replace** direct leaf reduction on
legacy hits by comparing the stored legacy word. Import the relevant
legacy proof, prove aN=legacy.cN via A_N, Recover.lastThree and
legacy.CN. For N>1 derive the A_N proof locally from prior stage
tests, cached and phaseNext as in Join. Do not import Join.
Traverse the old tree using the actual pivot and require leaf key
equality. On misses use the original test. Prove

    ∀ t, reuseTest aN legacy.tN t = true → Tree.test aN t = true

under the above equality with legacy.cN=Tree.read legacy.aN legacy.tN,
by induction and Tree.join. Use hit : Tree → Nat → Option Nat, descending by < pivot, returning
some word only for equal leaf keys, none otherwise. On a hit compare
to the proposed word and fail on disagreement. On none use L4 if
integrated, direct aN otherwise. The generic helper imports only
Uniform2754Host. Stage1LL/LR/RL/RR import Alias29Check21B and LDefs.
Stage2 imports Stage1 and Alias29Check21C. Stage3 imports Stage2 and
Alias29Check21D. For stages 2 and 3 the four LL, LR, RL, RR subtrees
are in the unsplit files in this closure. Replace terminal checks in
those files, leaving the alternative split modules out. Prefix private
copies of A2,A3,V1,C1,V2,C2 and prerequisites with reuseLocal.
**Keep** q1LL, q1, q2, q3.
**Check** T, LStage1LL, LStage1, LJoin, LSizes. Across q=15..21,
39,501 of 104,181 first-three-date keys use legacy hits. Stop at N=3.

### L4 · Precompute group records

**Depends** on none. **Files** Uniform2754LoadRecord (new), LRecords4 (new), LStage4.
**Replace** groupDebt's non-tail total3 by a record per
(q,j,k,x,y,tx,ty,a,c) within fixed U,F. Use the D_i,Z_i,H_i,L_i,J_i
coefficients in T's group section, including the scalar-only case
D_i=scalar·val and other components zero. For m the incoming multiplier,
S=2^192 and O the number of odd H_i, prove

    total3 (fun i => edge (max 8 j) b s k a c i m
      (fun h => F (tagKey i (t-i) x y h tx ty))) (t+1) =
      ⟨∑ i=0..t, ceil (m*D_i) S,
       m*Z+(m*H+(m%2)*O)/2, m*L+ceil m 2*J⟩

where capital letters without subscripts are sums. Split by k and
prefix, build each record once, check its components by equality to
the fold, then test all z,tz under it. Keep tree order by checking
a directory from original leaf keys to records. Wrong keys fail.
Only apply for q=15..21, u=16, Suggest.keys and t+x+y<11.
Define t=k+a+c, rem=min y (q−t−x), tz'=min ty rem. Check
ty≤y, rem=y and tz'=ty before using a record. Keep the exact
original tail. Add LRecords4 importing LDefs and Uniform2754LoadRecord.
It owns one list of records per k=0..10, sorted lexicographically
by (x,y,tx,ty,a,c). Within k the directory is a sorted list of
(key,index) pairs. Use binary search, check key equality again in the
record at index and reject any missing or mismatched required key.
Validate consecutive 64-record slices against the original fold of
all unscaled fields, including every D_i and O, with fixed q,j,U,F
from a4. A single sampled multiplier is insufficient. Join slices to
`valid4 : validRecords 16 21 7 (memo v3) (memo c3) records4 = true`.
For any subtree t prove
`validRecords 16 21 7 (memo v3) (memo c3) records4 = true → batchTest records4 t = true → Tree.test a4 t = true`
where the first premise means the proposition proved by valid4.
Induct over t, using the record equality per hit and the old leaf test
outside scope. Stage4 imports LRecords4, replaces all terminal proofs
and keeps its joins. For L5 let the record contain V and M checked
against the D_i fold, with the same validator and lookup theorem.
The generic LoadResidue arithmetic imports IntegerBase under its
Alias29 prefix and is imported by LoadRecord. It has no cell imports. **Keep** q4, then q1..q10.
**Check** T, LStage4, LJoin, LSizes. 23,408,700 unscaled edge requests
→ 2,608,956 inside 488,432 records, independent of L3.

### L5 · Batch flat rounding

**Depends** on L4. **Files** Uniform2754LoadResidue (new), LStage4.
**Replace** L4's first component when 1≤t≤10. With R=S² define
V=∑ ((S−D_i%S)%S) R^i and M=∑ (S−1) R^i over 0..t. Prove

    ∑ i=0..t, ceil (m*D_i) S =
      (m*D + ((((m%S)*V) AND M) % (R−1))) / S.

Use T's no-carry and residue-sum proof. Keep t=0 scalar. **Keep**
q4 and the L4 total3 equality. **Check** T, LStage4, LJoin, LSizes.
4,142,138 multi-edge groups each reduce to one reconstruction plus
89,110 singleton groups. Benchmark with the same L4 partition.

## Excluded tables and sibling modules

All module names in this section start with Uniform2754. Excluded
names refer to staged originals from tables/EXCLUDED.csv. Generate
small expressions or checked candidates, never admit the producer.
Use the exact matched RHS from each input, including parameter
differences. Keep every terminal comparison. Byte counts are the
in-memory template substitutions before helper and proof overhead.

### F1 · Fusion depots

**Depends** on none. **Files** RimArithmeticFusionDepotEarly34 and
DepotLate34 with the same RimArithmeticFusion prefix.
**Replace** col0 through the last store decoder by
`def store : Shelf := shelf n w table`, moving table above store.
Keep Early's Cap.lookup 3 n grid and Late's trim n.
**Keep** `available : ∀ z ∈ domain, ∀ j ≤ n, shelf n w table z.1 j = store z.1 j`
by reflexivity. **Check** A, both depots and F2's two block pilots.
5,674,114 bytes. Compare only on the stated domain.

### F2 · Fusion pairs and sums

**Depends** on none for the pilot, F1 for combined rollout.
**Files** RimArithmeticFusionLate34TrimBlock500At0N6 and
TrimTree500At0N48, then Early34 with 900 replacing 500 and all
remaining TrimBlock and TrimTree matches in A. **Replace** a0,a1 by
compact p0,p1 and prove `aI_eq : compact pI = aI` by rfl.
Use A's count_tables regex to set bothAt to the exact left expression
in okSmall and finalTableAt to the left expression in check. Keep
prune parameters separately. Derive the two equalities in pairSmall
and sum_ok pointwise by reflexivity and List.all_eq_true. Keep quiet,
grouped, fits, sumSmall and the original weight rewrites.
**Keep** with (s,D)=(56,fun c h => c+h+Adaptive.loss (0,0) ≤ n)
for Late and (179,Depot.demand) for Early

    link : Chain n w s table D batch answer
    certified : Chain n w s table D support answer
    segment : Chain n w s Depot.table D
      ((Adaptive.SupportK.routes.drop offset).take count) answer

where K, offset and count come from the existing segment and table
is Depot.table in tree modules. **Check** A, both blocks, their two
trees and first numeric consumers. 2,714 rank lists, 1,357 pairs,
516 sums, 312,367,751 bytes. Use direct expressions for this pilot.

### F3 · Rim pairs

**Depends** on none. **Files** RimArithmetic followed by DefOneValues,
DefDoubleValues, DefShutTargetValues, DefShutSideValues, EndLagValues,
DefCenter and EndLastValues. **Replace** each pair literal matched by
R's tables regex by the expression E from its following theorem.
**Keep** `p_eq : p = E` by rfl, beginning with
`pairOne0_eq : pairOne0 = onePair 0`. **Check** R, DefOneValues and
RimArithmeticDefOne, then the other six modules with consumers.
547 pairs, 16,016,231 bytes.

### F4 · Exact ledger factors

**Depends** on none. **Files** RimArithmeticEndExact78.
**Replace** each row-major candidate78 literal v at (c,h) by
`(hex(v/d^e) * 1070755200000^e)` only if shorter, with
d=1020·32400², e=78−c−h. Assert zero remainder in all 3,160 cases.
**Keep** `candidate78Checked : crossTest 78 candidate78 = true` and

    candidate78_le (c h : ℕ) (hc : c+h ≤ 78) :
      (get (lookup candidate78 c) h : ℚ) / paddedDen 78 h ≤ limit sparseReceipt c h

with the same crossReceipt proof. **Check** R and RimArithmeticEndExact78.
755,784 bytes. No rounded substitution.

### B1 · Low and wide profiles

**Depends** on none. **Files** PairedLowProfile{17,28}B{7,9} and
their OK modules, plus 28's L and W. **Replace** low and wide bodies
by `fun k d i => (capital registered 16 b k d flag i, slab registered 16 b k d flag i)`
with flag false and true respectively. Keep high and data branches.
**Keep** `checked : Verified b Q D data` at (Q,D)=(17,8),(28,9).
For 17 introduce the low and broad binders and use rfl, retaining
the middle coversMatrix check. For 28 keep the OK assembly and prove
lowOK and wideOK by introductions and rfl. **Check** A, both B9OK
modules, PairedLowRun28B9 and PairedLowRun28Done. 43,118,541 bytes.

### B2 · Run mask candidates

**Depends** on none for the pilot, B1 for combined rollout.
**Files** PairedLowRun17B10, PairedLowRun28B4, new PairedLowGenerate,
then all 198 Run parents. **Replace** offers and enormous literals by
one evaluated pair after source and raw. Extract the mask as in R
using bit 6*((9*x+y)*9+z)+k. For 0≤x,y,z<9, k<6 and f<3 put
raw false f k x y z + 1 at digit 3*k+f of the column if selected,
zero otherwise. Return zero outside the box. Pack raw true f k 0 0 0
at the same digit of enormous for k≤q. Reject digits ≥2^208.
Evaluate with arrays from b=10 down to 2 using stage at q=17,
trimStage otherwise, retaining the current source on misses.
**Keep** `digits : coherentCheck offers = true`,
`broadOK : wideTest q raw enormous = true`, every
`partI : test raw offers lo n = true` and `replay28 : ReplayBound 28`.
**Check** R, both parent pilots and Run17Done, Run28Done under
PairedLow. 41,282,368 bytes. There are 202,493 selected rows.

### B3 · Batch Run test siblings

**Depends** on none. **Files** the 654 untimed PairedLowRun X modules
identified by T and their importers, starting with Run28B4 and Run28Done.
**Replace** sibling files within each parent by groups of at most three
in numeric X order. Keep the first module name per group, append the
other namespace bodies, replace imports of removed siblings throughout
the closure and deduplicate. Preserve each original lo,n even where X
indices skip. **Keep** every `partI : test raw offers lo n = true` and
the consumer replay theorem. **Check** T, surviving Run28B4X modules
and PairedLowRun28Done. 654 → 290 modules, 364 fewer starts with
unchanged arithmetic. Do not group across parents.

### B4 · High sheets

**Depends** on none. **Files** ChainCompactHighQ30 (new), the eleven
PairedHighQ30 Data modules, then Q34 and Q44 with twelve each.
Use ChainCompactHighFast.buildFast in its Compact namespace. **Replace**
localWords, tailWords and wideWord by projections of one evaluated
Sheet per tag in Compact.Generated, with zero on list misses. Generate
in descending b=10..2 at u=16, then b=1 at u=16,32 and also 64
except q=30. Use D=8,8,10 respectively for q=30,34,44. Start with
Compact.terminal q then Compact.output (b+1) of the preceding sheet.
Keep output and tails in Data verbatim. Import the new Q module there,
never import Data in Q. **Keep** for each old next function N

    tailKfF : Mass.checkFast u b N tails k f D (q-D) = true
    tKfF : Mass.checkFast u b N tails k f D (q-D) = true
    tailKfF : checkCheap u b N tails k f D (q-D) 13 = true
    pairK : checkPair u b q D N output tails k = true
    partKxI : piece u b q D N output tails k i = true
    localK : checkLocal u b q D N output tails k = true
    broadF : runHit (sharedBroad u b q N) wideWord 0 (q+1) f = true
    wF : runHit (sharedBroad u b q N) wideWord 0 (q+1) f = true
    complete : StageBound u b q D N output

wherever declared, retaining existing split ranges verbatim. Leave K,
Wide and Joined files untouched. Cases with checkCheap, checkPair or
piece retain those precise tests.
**Check** R, PairedHighQ30B10Wide, K0..K5 and Joined with that same
prefix, then the q=30 entry and both first-width consumers. 35 sheets,
19,126,652 bytes. Use the candidate interface in
[the gate plan, S2](../Uniform2754GatePlan.md).

## Exact staging and integration order

The two lists emitted by `tools/cost_targets.py CARD --stage` and
`tools/cost_targets.py CARD` are authoritative for the pilot inputs
to overwrite and the probe imports respectively. Use aliases B1seven,
B4Q34, B4Q44 for the named follow-on runs. Only the stage list gets
generated. All other excluded files come from the original inventory.

* **F1 and F2.** F1 uses original blocks and trees. For F2 stage the
  eight N6 blocks at offsets 0,6,…,42 followed by the At0N48 tree on
  each side, Early34/900 and Late34/500. Use original depots for the
  isolated F2 measurement. For the combined measurement take the union
  of F1 and F2 outputs. Both At0N184 trees consume the respective N48
  results. Replay RimArithmeticFusionCompleted34.completed34 and
  ChainRimAccepted. The other tree branches remain unchanged.
* **F3.** Stage the seven matched inputs together. DefOneValues feeds
  DefOne, DefDoubleValues feeds DefDouble, both DefShut tables feed
  DefSide, DefCenter feeds EndCenter, EndLagValues feeds EndSecond,
  EndLastValues feeds EndLast. All have prefix Uniform2754RimArithmetic.
* **F4.** Stage EndExact78 and check all four RimArithmetic consumers
  DoubleCheck, CenterCheck, OneCheck, MarginCheck and ChainRimBridge
  with only the Uniform2754 prefix on the last.
* **B1.** Stage both 17 and 28 for B9 first. Commit proof edits in
  17B9OK, 28B9L, 28B9W and 28B9OK. Repeat B1seven replacing B9 by B7
  only once the pilot is integrated. Do not alter H0,H2,H4.
* **B2.** The source of the mask is the original excluded offers
  columns in each parent, parsed by R's tables routine. Use a 729-word
  array at (9*x+y)*9+z, each word with 18 little-endian 208-bit
  digits, and a 3*(q+1) digit array at 3*k+f for the wide word.
  Bound coordinates before indexing. An absent column is zero.
  For the evaluated previous result, read a selected narrow digit
  minus one only for w=false, f<3, k<6, x,y,z<9 and retained. Otherwise
  use the wide digit when the original directOrWide selects wide,
  f<3 and k≤q. On every other case call the original source at the
  original arguments. Keep the original raw and result definitions
  for the tests. PairedLowGenerate imports the common cache and
  selection modules only. Each parent imports Generate and its own
  original dependencies. At b=10 start from memo (fastFinish q).
  For b<10 the isolated pilot reads the original next parent's result.
  In the full run load the next parent's arrays in place of recursive
  memo calls for the candidate. Proceed 10 down to 2 within q. No
  parent imports an X or Done proof. At q=17 also retain the separate
  W check. B2 owns parent generation, B3 owns all importer edits.
  First test B2 with old X modules, then B3 with original parents,
  finally stage B2 outputs over the B3 commit and probe both Done files.
* **B3.** On the clean baseline run
  `python3 -I -B tools/cost_targets.py merges "$TSV"` and save stdout
  privately before editing. Each line gives old module, survivor and
  importer. Append the bodies in emitted order to each survivor,
  preserving namespace closures, deleting only redundant imports.
  When old differs from survivor remove old from src and lakefile.toml,
  replace the import in the specified Done module, and deduplicate
  imports without sorting. For 28B4 use X0 for 0,1,2, X4 for 4,5,6
  and X7 for 7,8. There is no X3. Verify 290 survivors over 198 parents
  and 364 deletions on expansion. Replay each affected Done.
* **B4.** Define ChainCompactHighQ30, ChainCompactHighQ34 and
  ChainCompactHighQ44 importing ChainCompactHighFast. Each tag T
  names Compact.Generated.sT. Project localWords i from sT.1[i]?,
  tailWords i from sT.2.1[i]? with getD 0 and wideWord from sT.2.2.
  The exact first-width consumers after the PairedHigh prefix are
  BundleQ30B4Q30B3Q30B1U16Q30B1U32, BundleQ34B1U16Q34B1U32Q44B8Q44B7,
  BundleQ44B2Q44B1U16Q44B1U32Q30B9, Q34B1U64Joined and Q44B1U64Joined.
  Run Q30Entry, Q34Entry, Q44Entry respectively and Bind. Only the
  selected q changes per pilot. Other q values in mixed bundles use
  the original sources.
