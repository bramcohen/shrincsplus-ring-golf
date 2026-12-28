# First use at the cut at 12

**Conditional paper bound.** At width 16 and date 11 all rows 0 through 10 fit. Row 10 costs at most **18,370,352,733 ticks** against **18,926,755,840** booked. The optional refinement for a last outer gives **18,138,091,452**. One μG is 2³² ticks. These bounds require a new initial payment rule in addition to the [J11 prefix comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridJ11.md#L32-L39) and the [seven changes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridChanges.md#L1-L5). They do not prove a bound on the existing Lean grid sum.

The expensive D term from an untouched different owner stays in the sum. The saving comes from using the **first site that can actually be requested** on each of the other cold supports. In particular, three named helpers see the same target. Average their product over that target.

## 1. Payment on a cold support

Fix the target, witness plan, projected records and trimmed supports. Use the encoded support for near. The cut is b=12. A cold label starts off center. Keep the actual cardinality for the completely unused lane as in [Idle.debit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754CompleteIdleBins.lean#L125-L131). Keep all hot payments. For an active cold lane L allow an initial payment R(L) in full tape counts. This replaces its opening debit, including any initial discount. The following is a sufficient certificate.

* Set E(A), E(B), E(C), E(D) to 12, 16, 20, 24. For E(L) ≤ t < 36 test the two alias sites of the target at t, and all marks at t with date i ≥ max(b,E(L)−4), generation a ≤ 8, t=i+1+a and offset 0 ≤ x ≤ ⌊2ᵃ/2⌋. For 36 ≤ t ≤ 44 test every site.
* For every tested site y and every subset V of this support with site t equal to y, require [Sparse play blank V t R(L)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29ContactsSparse.lean#L9-L17). Use one R(L) for **all** the tests. An empty subset costs zero.

Here is the proof on each actual compatible trace, before passing to abstract legs. Ignore the initial idle operations. Under [backward propagation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalPoolRule.lean#L49-L58) an idle step sends A to B, B to C and C or D to D, except that B stays B on the last step. Consequently the [earliest date](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalDiscount.lean#L20-L24) cannot decrease going forward through these idles. A noncentral direct run or an early mark takes A. A late mark takes B. The [test for now](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalTiming.lean#L14-L18) gives slot+1+grade ≥ 4 on a late mark and actual generation is at least the grade. Hence both the site and the mark date pass the lower bounds above. For a terminal selection the only noncentral active [terminal lane](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalFinalCap.lean#L20-L21) is B at 36.

1. For a first direct run r in word s, the label is still cold, so the toll is one. By [contact](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29ContactsTransfer.lean#L11-L18) and [usedAlias](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29ContactsReturn.lean#L22-L27) the common prescribed site at s+r.first is an alias. Apply the certificate there. Use [paidAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairDepart.lean#L21-L29) and Credit.afterRun as in [visitRun](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalDepart.lean#L46-L56) to obtain an ordinary account with Credit.done s r R(L). Then [runAfter](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalRunLe.lean#L55-L58) pays its reserve from R(L) times the ordinary run rate.
2. On a first mark u, use [store](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalStored.lean#L22-L26) with M=R(L). Its source obligation ranges over every group of generation a from u.grade to 8. Each member has an allowed offset by [inGroup.hit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29PinFlexSelect.lean#L12-L20). For [Club.one](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29PinFlexClub.lean#L8-L15) restrict further to the common site and use the certificate. No sum over offsets occurs. This gives the marked account on every subset. Apply [markAfter](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalMarkLe.lean#L26-L33) to pay its reserve.
3. If all words were idle, arrival at 36 is still off center by the physical start condition. Use [Distant.input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalDistant.lean#L12-L20) with active parameter R(L) and the original cardinality for the [inactive bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalDistant.lean#L48-L67). When the terminal selection is also idle use the D bound as the unused active parameter. Only the cardinality enters the product.

In the first two cases the new account is [ready on subsets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalFlow.lean#L51-L66). Continue with the usual [one-step inequality](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalTelescope.lean#L35-L51). All earlier idle rates were one. Equivalently, defer choosing a first payment until the complete backward lane is known, prove the product inequality on that trace, then sum by lanes. The first payment is independent of the particular trace with that lane. This leaves the policy, the rank tests, and every transition rate after the first use unchanged. In particular there is no second density multiplier on the first payment.

## 2. Computing the certificate

For a fixed site at u let M=massAt u S, the [peak fiber multiplicity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainThreeTight.lean#L37-L41) times 2^(46−u). This pays sparsity there. For fixed directions from u through bit 43, allow all four endings on the two remaining bits. For a fixed later site at t=u+h, [pin](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29PinPrice.lean#L27-L41) gives the price

    M ρ(h),       ρ(h) = ceil(2^h / 2049) / 2^h.

Indeed at most ceil(2^h/2049) length-h strings take one prescribed site to another. At h≥11 this is at most M/2048, since 2^h/2048 is then an integer. If the destination cannot be reached the price is zero. Alternatively, for a free start at b, each fixed length-h string and destination determine at most one start site by invertibility of doubling. Summing the 2^h possibilities preserves massAt b S. This also explains the full [fresh charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754CompleteDebit.lean#L23-L25) in D.

For an initially different owner at site 12, each of the fifteen owners contributes at most two prefixes per site. At 13 it contributes at most four. The normalized price at either site is therefore at most 1/2048. Use this at the cut on untouched labels and for the three marker appointments from different owners. Keep the original marker factors on word-zero releases. Keep p(v)=1/1920 at v=7,…,11 in the word matrices.

## 3. Named roles

Reflect all future turns if necessary to put target bit 11 at zero. Use coordinates relative to the target site at 12 transported by doubling, modulo 2049. Each role fixes the following site ξ at 12+r.

| Role | ξ | r | Shapes using it |
|---|---:|---:|---|
| Far, generation zero | 1026 | 0 | 0 |
| Far, generation one | 1028 | 1 | 1, 2 |
| Middle | 1027 | 1 | 0, 1, 2 |
| Near, generation zero | 2 | 1 | 1 |
| Near, generation one | 4 | 2 | 0, 2 |

For far and middle, a marker with offset x fixes 2^(r+1)−1−1024−x by [orientation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29Geometry.lean#L45-L51). Use x=0 for far and 1 for [middle](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridSlots.md#L48-L50). For near, the [encoded path](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridChanges.md#L45-L58) is at 1 at the cut. For generation g the g+1 turns through 12+g are prescribed. Take the first free site at r=g+1. If there are P original prefixes to the near marker, the encoded mass at that free site is bounded by P·2^(46−13−g). This is the same nominal bound as near idle, including the forced turn. The [grant and centered carrier](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridHandoff.md#L46-L48) leave a factor 2^g for the entire shape. Use the same bounds after trimming, even when actual idle is smaller.

Let Y be the 12 target bits starting at site 12, in normalized order. Write y for its first h bits interpreted as an integer. In lane B, C or D put f=0,4 or 8 respectively. For f+4 ≤ h ≤ 12 the possible helper positions lie in

    [ξ 2^(h−r), (ξ+1) 2^(h−r)−1]   modulo 2049.

Test intersection with y+1024 and y+1025. For each relative marker date e with max(f,h−9) ≤ e < h put a=h−1−e, n=2^a, H=y−(y mod 2n). Also test the following positions for 0 ≤ x ≤ ⌊n/2⌋, by the [sibling frame](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Alias29PinCone.lean#L6-L6) and the same orientation formula.

    bit e zero     H + 2n − 1 − 1024 − x
    bit e one      H + 1024 + x

Take q(L) to be the maximum of 1/2048 and 2^(r−h) over successful tests. When h−r≥11 the uniform bound already suffices. This covers all h≥13, including the terminal tests. For each Y and shape multiply

    2^g ∏ over its three roles (1 + q(B) B + q(C) C + q(D) D).

A is excluded by [honest first use](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridChanges.md#L101-L121). Keep the [named B test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridChanges.md#L168-L188) for the first transition. Sum over shapes and average over Y. There are nine joint profiles with multiplicities 16, 16, 240, 240, 256, 768, 768, 768, 1024. The constant term is 5. The coefficients of B, C and D are 77/2048, 107/4096 and 545/65536 respectively.

**Where to average.** The current [costAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainThreeTrim.lean#L136-L144) uses a zero extension of the head. For this payment first work at a fixed actual target and split the uniform direction sum into its 12-bit head, Y and the remaining bits. For each fixed head, reflection permutes Y. Prefix observations and the inner tests through date 10 use no target turn after 11. The named sites relative to the doubled origin and the forced near turns depend only on the head. The price may inspect Y, but admission and the [policy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainRepairPhysicalAdaptive.lean#L19-L33) do not gain any such input. The first-use bounds are invariant under terminal swaps. All later supply bounds apply for each fixed target and give the same four numerical tables for every Y.

Thus use the [opening product](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainThreeOpening.lean#L76-L81) at fixed Y. In the analogue of [charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainThreeProfilePrice.lean#L42-L60) take the inner average of that product before returning a bound for one head. The [selected-inner sign factors](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridReserved.md#L5-L11) involve only the head and can still be taken after this average. Multiplying three marginal averages, or instantiating the old [byGrid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/src/Uniform2754ChainThreeGrid.lean#L173-L188) with a smaller fee, would skip a required step.

## 4. Other cold labels

Use the last recorded release at u, including the [selected silent rule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridChanges.md#L208-L214). Keep all selected inner and outer payments. For unused different owners without a retained activation let P=∑ p(v) over v=7,…,11, equal to 5/1920. The conservative active factors are as follows.

| Class | A | B | C | D |
|---|---:|---:|---:|---:|
| Unused different | 1/2048 + P/512 | 1/2048 + P/512 | 1/2048 + P/512 | 1/2048 + P/512 |
| u=1,…,4, in units of 2⁻²⁰ | 2054 | 518 | 518 | 518 |
| u=5,…,7 | 1/512 | 1/512 | 1/2048 | 1/2048 |
| u=8,…,12 | 0 | 1/512 | 1/512 | 1/2048 |

Idle costs one in each class. For the last two classes the matrix has already split off idle and charged 1/512 for active. Hence use relative factors 1 and 1/4 there. Keep the existing 1/512 comparison wherever shown, and the A exclusion on late exits. For a first-word release, B or later has gap at least 12. For releases at 5 through 7, C or later has gap at least 13. For releases at 8 through 12, D has gap at least 12. Apply §2 to that fixed release site. The bound is available even if departAt would have used a fresh account. Sum over prefixes through that site before using the single suffix bound per prefix as in [Pairs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridPairs.md#L21-L26).

For an unselected last outer use the [Reserved calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridReserved.md#L39-L41). On a first-word exit only gaps nine and ten can contribute, costing at most 1/512 + 1/1024 in site factors. Multiplication by 1/512 adds at most six units of 2⁻²⁰. Nothing after u≥5 can reach one by site 11. Optionally replace the **ending** factor for an unselected last outer in D by 1/2048, since even site 11 is at least thirteen steps from 24. This gives 1/2048 + P/2048 on unused D and rounds 512+6/4 up to 514 on first-word D.

A selected outer at v≥7 cannot be followed by another appointment by 13, by the [spacing bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridPairs.md#L13-L17). It can still end the record. The [multiplier four](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridReserved.md#L9-L15) covers the 1/512 ending against any of the positive base allowances, all at least 1/2048. Keep the unselected allowance as an additional upper bound. No selected witness is omitted.

## 5. Replay

Use the [checker](scripts/Uniform2754WorkerThreeFirstUse.py) with the [Pairs toolchain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/ThreeGridPairs.md#L1-L5) and the scripts at [577725f](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/scripts/three_grid_j11.py#L1-L44). From the repository root run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeFirstUse.py
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeFirstUse.py --pilot
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeFirstUse.py --rows 0 1 2 3 4 5 6 7 8 9 10
```

The first command checks the 101,040 site comparisons by following both children, enumerating offsets and comparing the resulting sets with the interval formula. The pilot runs row 10. The full command reuses the [J11 matrices and prefix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/scripts/three_grid_j11.py#L35-L69) with only the different-owner marker cap replaced inside prefix. It takes the [four suffix tables](https://github.com/bramcohen/shrincsplus-ring-golf/blob/577725fdf6e058f464cb02a324b6fd10d45ee230/docs/reduction/scripts/three_grid_j11.py#L18-L32) at degree row+5 with the scale 1/2 policy. For a monomial Bˡ Cʸ Dᶻ and ordinary counts (a,b,c,d), look up table l at (k,a,b+l,c+y,d+z), where k counts centers. Multiply once by a! (b+l)! (c+y)! (d+z)!. Distinct role assignments already occur in the polynomial. Retain the original weight, unit cap and ordered multiplicity. All divisions onto the 2⁻²⁴⁰ mesh round up on nonnegative terms. The final conversion to ticks rounds up once.

| Row | Booked ticks | Conservative | Refined | Slack using conservative |
|---:|---:|---:|---:|---:|
| 0 | 16,384 | 6,364 | 6,364 | 10,020 |
| 1 | 401,408 | 195,266 | 195,023 | 206,142 |
| 2 | 4,251,648 | 2,424,810 | 2,418,297 | 1,826,838 |
| 3 | 27,947,008 | 17,856,550 | 17,783,017 | 10,090,458 |
| 4 | 129,998,848 | 91,159,969 | 90,658,866 | 38,838,879 |
| 5 | 463,421,440 | 352,013,433 | 349,613,471 | 111,408,007 |
| 6 | 1,339,383,808 | 1,082,195,241 | 1,073,452,038 | 257,188,567 |
| 7 | 3,207,168,000 | 2,752,787,965 | 2,727,221,680 | 454,380,035 |
| 8 | 6,603,964,416 | 5,946,719,065 | 5,884,582,283 | 657,245,351 |
| 9 | 11,835,736,064 | 11,127,932,791 | 10,999,235,497 | 707,803,273 |
| 10 | 18,926,755,840 | 18,370,352,733 | 18,138,091,452 | 556,403,107 |
