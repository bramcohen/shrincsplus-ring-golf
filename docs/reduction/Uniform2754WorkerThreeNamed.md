# All three named labels can start in C

At row 10, j = 27, width 16, **all three named labels can wait
through both four-turn words and then supply separate needed
visits**. The first-word test on named B leaves this history
intact. Sections 1.1–1.2 show how three ordinary labels can
use A, B and C alongside them. Sections 2–3 prove smaller
charges for the two generation-one marks and give a common proof
with the [encoded near charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/621474c83c3dbfef0cfaee583806bdde333b3014/docs/reduction/ThreeGridNearCredit.md).
These are paper results for the [seven changes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/docs/reduction/ThreeGridChanges.md).
The example establishes feasibility. It gives no lower bound for
the price of the full family.

## 1. One simultaneous history

Use [shape two](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754OrdinaryHistoryThreeCost.lean#L12-L13).
Set the target owner and all its turns to zero. A prefix code is
the owner times 2^28 plus the first 28 turns, earliest most
significant. Read the next column as consecutive bit strings from
turn 28, padding to the right with zeros through turn 45.
Write [u]ₖ for the k-bit representation of u with leading zeros.

| Original labels | Prefix code | Further bits | Site at 28 | Site at 29 |
|---|---:|---|---:|---:|
| One center | 0 | 0 | 0 | 0 |
| Far | 805308739 | 0 [129]₈ | 514 | 1028 |
| Middle | 805308738 | 1 [514]₁₀ | 513 | 1027 |
| Near | 805308738 | 0 1 [1029]₁₁ | 513 | 1026 |
| Ten others | 3 · 2^28 | 0 | 192 | 384 |

The entries in the last two columns are residues modulo 2049.
In [the frame at 27](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinCone.lean#L6-L6) the sibling is 1 and
the orientation is reversed. At generation one the coordinate
1024+x represents 3−1024−x modulo 2049, giving the three sites
in order at x = 0,1,2. Near takes the required outward turn one
at 29. The inserted label takes the target prefix through turn 27,
one at 28 and zeros thereafter, as in the
[prescription](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainThreeUniform.lean#L73-L79). The
[auxiliary near path](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/docs/reduction/ThreeGridChanges.md#L45-L58) uses sites 1,2,4
at 28,29,30 and agrees with the original near path from 30.
Use the physical originals to test the first miss.

Use the following rank words in slot order for the target and
all helpers. For every other word use equal legal ranks. Give
the center the same guard word as the target.

| First turn | Target | Helpers | Losing center turns |
|---:|---|---|---|
| 24 | 0 0 5 7 | 0 0 6 6 | 27 |
| 36 | 0 1 4 7 | 0 0 6 6 | 37, 39 |
| 40 | 0 1 4 7 | 0 0 5 7 | 41 |

These are complete [rank words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PathWord.lean#L8-L23).
The [rank equivalence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PathRanks.lean#L9-L32) lets us use the
three choices together. The checker reads the middle and last
alphabets directly.

The center passes every earlier turn. At 27 it loses and no
other original visits or sends to 1. The pairs of children of
the original sites at 28 fail to cover 2 and 3. This gives
[First](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29ContactsRepair.lean#L133-L137). At 29 the pairs of
the three marks are {7,8}, {5,6}, {3,4}. In particular they
cover 4 through 7. A child in such a pair is visited or sent to,
so [Joined](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29ContactsRepair.lean#L41-L54) supplies the missing
sibling two levels down. Use the
[atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainThreeAtoms.lean#L70-L78) with e = 0 and no extra.
The [remainder](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainThreeRestart.lean#L18-L33) is empty. Take no
inner witnesses before the miss.

The center supplies every turn from 28 through 43 except 37,39,41.
Far, middle and near respectively move from 1025 to 1 at those
turns. At each such turn deleting that particular helper leaves
neither direct service nor both children, on both the original
list and the list with the inserted and auxiliary paths. This claim
uses the [rank test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairSlots.lean#L18-L23) and
[Immediate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29ContactsRepair.lean#L49-L55). It only concerns these
two tests.

In the [words at 28 and 32](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairEvidence.lean#L20-L24) use the
center for direct service. Include the inserted center at 28
as well. The empty list of holes admits the
[empty offer](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairGather.lean#L36-L40). The three roles are cold,
have no direct events in either word and take no marks there.
In [Finish](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairFinish.lean#L20-L32) take the center and the three
roles. All eight turns are heard. Each
[row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinEndTable.lean#L10-L14) is empty, the three visits
make their labels awake and the same center supplies
[all four requirements](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29ContactsMasks.lean#L9-L11) by
[equality of ends](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29ContactsGuard.lean#L148-L152).
Only the center is live at 36.

Thus each role is in [B at 36](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalFinalCap.lean#L20-L21). Apply
[idle](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalPoolView.lean#L40-L47) and the
[backward rule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalPoolRule.lean#L49-L58) twice. At 32 the last
flag is true and gives B. At 28 it is false and gives C.
The [named B test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/docs/reduction/ThreeGridChanges.md#L168-L188) at 28 counts zero.
The history uses positive word masses in the local draw space.
It does not identify a key or a particular signer run.

### 1.1 When the first word uses A, B and C

Here the opening fee is charged once, even if the first word
leaves that helper idle. Take a compatible pair of words and write
Aₛ, Bₛ and Cₛ for their lane counts at boundary s. At 28 let a be
the number of fresh runs, m the number of marks, e the number of
early marks and j′ the number of labels in B at 32 with a nonidle
operation at 28. The [lane identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/src/Uniform2754ChainRepairPhysicalPoolRule.lean#L68-L85)
and the [choice of last word](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/src/Uniform2754ChainRepairPhysicalBackward.lean#L21-L36)
give the following partition.

| Lane at 28 | Count | Operation at 28 |
|---|---|---|
| A | a + e | Arrives, joins or early mark |
| B | m − e + A₃₂ | Late mark or idle before A at 32 |
| C | B₃₂ − j′ | Idle before B at 32 |

Indeed a label with A at 32 must have been idle at 28. At 32 the
same rule with the last flag set gives B for a late mark or for
idling into terminal B. Terminal A is empty. Thus C at 28 can
pay for a late mark at 32 or wait through both words. This also
explains the [two steps of the count recursion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/docs/reduction/scripts/three_grid_exact.py#L171-L188).
There is no terminal C or D to generate D here.

For named B the second option in its row is excluded by the
[second-word test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/docs/reduction/ThreeGridSecond.md#L16-L26).
For ordinary B it is possible. In particular a bound by the
number of late marks alone would fail on the following draws.

### 1.2 All three ordinary lanes together with three named C

Keep §1 except for three of the ten spare helpers and the rank
words at 28, 32 and 36. First use three different-owner prefixes
with no projected flags. The site column gives the residue at 28.

| Lane | Prefix code | Site | Further bits | Visit |
|---|---:|---:|---|---:|
| A | 268435904 | 512 | 1 | 29 |
| B | 268437377 | −64 | 0 | 32 |
| C | 268437437 | −4 | 0 | 36 |

| First turn | Target | Helpers | Losing center turns |
|---:|---|---|---|
| 28 | 0 1 3 8 | 0 0 4 8 | 29 |
| 32 | 1 0 4 7 | 0 0 5 7 | 32 |
| 36 | 1 1 3 7 | 0 0 6 6 | 36, 37, 39 |

All six listed visits, including the three in §1, now pass the
same deletion tests. Add A to direct service at 28, B at 32
and C to the terminal set. Each new helper visits from 1025
to 1, has no other direct offer after the cut and stays cold at
the word boundaries. No new marks are needed. A and B therefore
come from fresh arrivals in consecutive words. C and the three
named labels wait for the terminal eight turns. In particular the
first word has zero late marks and one ordinary B.

The same six visits also work with three copies of the
[release at 16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/docs/reduction/ThreeGridOld.md#L5-L16). Give each of the
three helpers code 50201 through the first fifteen turns and
bit one at 15. Each sends from 1025 and leaves site 2. On
turns 16 through 27 use a twelve-bit word from the corresponding
pair below. Keep all later bits as above.

| Lane | Twelve-bit words |
|---|---|
| A | 516 or 2565 |
| B | 1989 or 4038 |
| C | 0 or 2049 |

The site at 28 is the word minus four modulo 2049. Both choices
per row give the required site without another
[projected flag](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/docs/reduction/ThreeGridChanges.md#L60-L83). There are no other
preimages among the 4096 words for that row. Thus conditional on
the releases and the fixed target, the three prescribed sites
have joint probability (1/2048)³ before charging any subsequent
bits. All eight choices give the same lane assignment and
comparison outcomes. This attains the three simultaneous fresh
site rates in the [old pool](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ab1a8647aa8d16535b4a1493d513e1496a2ffdd/docs/reduction/ThreeGridReserved.md#L28-L41).
It says nothing about attaining the extra payments for final
outers or all the other terms of the upper sum.

## 2. A common tariff test at 29

Fix the target and the local filtered support S for one label.
Use the image E as S in the near case. Let M be
[exactRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainThreeTight.lean#L37-L48) at **29** times 2^46.
Use the following [marked accounts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalAccount.lean#L18-L30), all
dated 27. The two far cases are distinguished by generation.
Leave the generation-zero far account alone.

| Role | Visit grade | Parameter | End tariff | Active tariff | Earliest later site |
|---|---:|---:|---:|---:|---:|
| Generation-one far | 1 | 2M/3 | 2M | 4M/1024 | 37 |
| Middle | 1 | M/3 | M | 2M/1024 | 38 |
| Encoded near | 0 | M | M | 2M/1024 | 38 |

Keep the Visits of the [two existing guides](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainThreeMarked.lean#L131-L143).
For near use block 24 and slot 3. This account certifies future
bounds. It adds no mark to the history. The
[tariff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairWindow.lean#L28-L30) uses
[returned](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairReturn.lean#L13-L13) for grade one and
[reused](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinFlexClub.lean#L17-L17) with
[lag nine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinFlexDelay.lean#L14-L14) for grade zero.

All three sites at 29 are fixed given the target and role.
For near the site at 28 and the first turn after it are fixed
as well. Hence the partitions by
[site and remaining bits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754CompleteDensity.lean#L18-L21)
at 28 and 29 coincide on E. In particular M equals exactly
massAt 28 E divided by two. This includes near generation zero.
The end tariff bounds the support size, while the
[idle debit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754CompleteIdleBins.lean#L125-L129) still uses
its actual cardinality. Use the new accounts on the same supports
in both the validity argument and the price. Keep the role tests,
the near image and the markers of other labels unchanged.

### 2.1 Earliest dates

For the first two roles the prescribed offsets are strictly less
than 2. The [delay lemma](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinFlexFresh.lean#L12-L26) gives
t ≥ 28+9 for every laterSite, with equality only at offset zero.
This includes the later markers, even when their date is 28.
In particular one must keep track of the actual offset before
taking the maximum over destinations.

Here is a common coordinate check that also handles near. In the
frame at 27 put h = t−28. For an
[alias](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinCone.lean#L29-L34) or a
[later proper marker](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinNested.lean#L37-L51) at t, the
coordinate is congruent to

    1024 + z,     2^h ≤ z ≤ 2^(h+1).

Near starts at coordinate zero at 28, so its coordinate lies in
[0,2^h). For 0 ≤ h ≤ 9 the two intervals are disjoint modulo
2049, including the endpoint 2048. At 36 the target is in
[the interval from 256 to 511](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinCone.lean#L19-L28). Near is below 256.
Far and middle start at 29 with coordinates 1024 and 1025.
At 36 their intervals are [−64,63] and [64,191] modulo 2049.
Thus no case is centered at 36.

## 3. Verification of the account fields

Let U be any subset of S. Use the same M for all these subsets.
By [sparseOfBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754CompleteQuotientOff.lean#L144-L154)
we have [Sparse](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29ContactsSparse.lean#L12-L17) with the blank
key at 29 and bound M. For any further subset sharing a site
at t ≥ 29 the sparse bound becomes

    M · ceil(2^(t−29)/2049) / 2^(t−29).

Indeed fix all turns from t through 43 in the test. The bits
between 29 and t form consecutive integers and the shared site
selects a single residue class. Apply the bound at 29 separately
for each surviving integer. This uses the same factor for the
two end bits at both dates. At gaps 8 and 9 the multipliers are
1/256 and 1/512. From gap 11 onward they are at most 1/2048.

Check [Stored](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalStored.lean#L14-L20) and its
[parent](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalMerged.lean#L14-L19) directly.

* **End cost.** Summing the sparse test at 29 over all suffixes
  through 43 gives |U| ≤ M.
* **Ordinary.** Each required common destination is either at
  44 or at a later site from §2.1. Thus the active tariff pays
  the sparse test. For an empty subset use nonnegativity.
* **Later.** The date is at least 27+1+12 = 40. The bound M/2048
  is at most one third of the smaller active tariff.
* **Next and carry.** For a later group at k with generation r ≤ 8,
  k < 36 gives t = k+1+r ≤ 44. Every group member gives a proper
  marker by [inGroup.hit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinFlexSelect.lean#L12-L18), since
  its offset is at most half the width. Each one-site subfamily
  therefore satisfies the ordinary test above. These are precisely
  the remaining [Club](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Alias29PinFlexClub.lean#L8-L15) bounds.
* **Final.** In [Window](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairWindow.lean#L32-L36) the sleep
  hypothesis 28 ≤ 27 is false. Carry was just checked. For idle
  repeat the [terminal input proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalTerminal.lean#L14-L91) with
  the ordinary bound and end cost already proved. Its run estimate
  uses the first arrival site, and its stamp estimate uses a later
  site or 44. The dark run uses end cost. The guard test uses 44.
  Nonnegativity and absence of a center at 36 supply the initial
  fields. This use of the proof needs no assumption of a completed
  Stored object.

This proves [readiness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainRepairPhysicalFlow.lean#L52-L53) since 27 < 28 and
U was arbitrary. Apply the same [resize](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bee06f6440ea7d1700a0750761d9cc440bb4eff6/src/Uniform2754ChainThreeTight.lean#L64-L66)
for empty supports. In particular there is no need to delay the
start of the opening account to 29.

## 4. Replay

From the repository root run the
[checker](scripts/Uniform2754WorkerThreeNamed.py) with assertions enabled.

    python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeNamed.py

It checks the rank words, paths and both deletion tests in §1,
including all nine additional triples in §1.2. It also checks
the preimage counts at 28, the coordinate intervals, the three
tariffs and all 195,328 suffixes from 29 at or after the
respective thresholds up to 44. The
account implications and the passage to the lane sum are on paper.
