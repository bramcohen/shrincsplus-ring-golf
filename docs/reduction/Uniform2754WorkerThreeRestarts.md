# First use at the early restarts

**The first-use prices alone leave an excess.** In row 10 the eight unaligned cells at dates 4, 5 and 6 cost 4.658347 μG rounded up against a booking of 3.164611 μG rounded up. The [earlier comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/ThreeGridRestarts.md#L17-L23) gave 24.246799 μG. The part with restart length zero still costs 3.734957 μG. An upper calculation above the booking leaves the proof open.

This is conditional on the [Restarts prefix and grant comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/ThreeGridRestarts.md#L25-L49) and the new [first-use payment](Uniform2754WorkerThreeFirstUse.md). Work at b=8 with j in {4,5,6}, width w=16·2^k, j+k≥5 and n=row+4 originals. The calculation uses the full degree n+1 and the scale 1/2 policy. The signed word calculation, all eligible restart lengths and the whole suffix starting at 8 remain in the sum.

## 1. Keep the carrier's first turn

Put t=j+1, δ=8−t and normalize target bit j to zero by reflection. The three roles have the same five pairs (ξ,r) as in [First use §3](Uniform2754WorkerThreeFirstUse.md#3-named-roles), now relative to the transported target at t. Keep all three shapes when j+k≥6 and only shape 2 otherwise, by [feasibility](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeAtoms.lean#L104-L108). The marker rate of each role is 1/2048 as in Restarts. The [grant](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeLabelFold.lean#L34-L44) divided by the carrier's prescribed-prefix denominator is two, which cancels the near forced-turn factor 1/2. All three shape polynomials now have constant term one.

Let Y be the normalized target bits starting at t, through t+11. Compute the named B, C and D site maxima as before with f=δ, δ+4 and δ+8. The first possible site has relative time f+4. If this exceeds 12 use just 1/2048. These are uniform bounds after any trimming at the cut. In particular at δ=1 the near role of generation one can use its fixed site at t+2, since its first allowed request is no earlier than t+5. There is no named B admission test on these unaligned cells.

The carrier starts centered at t. The [cut](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeGrant.lean#L170-L171) is t+g for near generation g. When g=1 the [imposed prefix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeImposed.lean#L31-L33) fixes its first turn to oriented zero. The [frame](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreePins.lean#L30-L32) reverses the [turn bit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29ContactsUncovered.lean#L10-L14) in our normalization. Thus the physical carrier turn is one. The carrier visits if Y starts with zero and sends if Y starts with one, including a losing send. After that first turn the carrier uses free bits. When g=0 the first turn too is free.

Split the second [word matrix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/scripts/three_grid_restarts.py#L24-L50) on whether the carrier send mask is empty. The visit and send parts each retain the original factor 1/2 for that first turn. This is the target-bit probability when g=1 and the carrier-turn probability when g=0. In the first case average the product of the three named polynomials over only the 2048 targets with the matching bit. In the second case average over all 4096 targets in both parts. For instance at j=6, k=0 the linear B coefficients after summing shapes are 49/2048 for visit and 33/2048 for send.

All earlier inner sign relations use bits strictly before t. The remaining alias, release and extra bounds below are uniform in Y. At fixed target each later free carrier turn pays 1/2 for either decision. The ranks are averaged jointly in each word, including the misses. These facts allow conditioning on just the first target bit for the prefix calculation. Add the two answers after settlement. For each fixed part use the inner target average of First use before taking the head bound, keeping any dependence on the first δ bits until they have been summed out.

## 2. First appointments of the extra

For positive e the [extra guide](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainThreeMarked.lean#L209-L216) fixes the marker of date j+e, actual generation a≤8−e and offset 0≤x≤⌊2ᵃ/2⌋. Let h=t+e+a be its site time. Each nonterminal appointment tested in [First use §1](Uniform2754WorkerThreeFirstUse.md#1-payment-on-a-cold-support) is a [later site](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Alias29PinFlexFresh.lean#L12-L26) relative to that marker. Indeed any alias is at time at least 8 and every tested mark has date at least 8, strictly after j+e. Its proper offset is less than the generation size. Hence the site time is at least t+e+9+[x>0], where brackets denote an indicator. The terminal dates also satisfy this bound.

A cannot occur. Under [backward assignment](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalPoolRule.lean#L49-L58) it requires a direct or early operation in the word starting at 8. Direct contact occurs by 11, and even the last possible early mark has site time at most 12 by the [now test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/src/Uniform2754ChainRepairPhysicalTiming.lean#L14-L18). The lower bound above is at least 15. Use honesty on actual traces before enlarging the opening sum.

For each of B,C,D take respectively E=12,16,20. Starting from the fixed site at h use the gap

    q = max(9 + [x>0] − a, E − h).

The active multiplier on its marker mass is 2^(−min(11,q)) by the site bound. This uses the actual generation even if the stored grade is lower. The original idle factor is one. Retain the atom fraction for each individual (e,a,x). For example positive x earns its extra turn only inside that atom's summand.

Select the extra by the multiplicity of its cold class, remove it once, and apply ordinary settlement to the remainder. For the marker site use p(h) on an unused different owner, where p(v)=ceil(w·2^v/2049)/((w−1)·2^v). As in [the earlier extra comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/ThreeGridRestarts.md#L45-L49), on word-zero and word-four exits use 1/512 only at h≥10 and h≥14 respectively, zero otherwise. Counting the cold carrier as a possible extra can only enlarge the positive sum. For these rows every e>0 requires an extra. The checker verifies this condition for every cell it replays.

## 3. Remaining cold labels

Use E(A)=8 and the other dates of §2. Write P=∑ p(v) over v=7−k,…,7. Idle costs one.

| Class | A | B | C | D |
|---|---:|---:|---:|---:|
| Unused different | p(8)+P/512 | 1/2048+P/512 | 1/2048+P/512 | 1/2048+P/2048 |
| Word-zero exit | 1/512 | 1/512 | 1/2048 | 1/2048 |
| Word-four exit | 0 | 1/512 | 1/512 | 1/2048 |

At a fixed site at time at least 12 each different owner contributes at most one part in 2048 by the binary prefix count. A last unselected outer at site at most 7 has at least thirteen turns to D. Word-zero releases occur by 4 and word-four releases by 8. They have at least twelve turns to C and D respectively. Use the original release, selected outer and A bounds elsewhere. In particular the matrix still includes the whole two-child service calculation.

Use the [unrestricted table at 8](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/scripts/three_grid_restarts.py#L203-L208). Multiply by the four lane factorials once and round up onto the 2⁻²⁴⁰ mesh. Combine this table with the named monomials, then the ordinary choices and the extra, rounding upward on nonnegative terms. Keep the factor (n)₃/2048³ and the original row and unit weights.

## 4. Replay and residual

Run the [checker](scripts/Uniform2754WorkerThreeRestarts.py) from the repository root with the [First use script](scripts/Uniform2754WorkerThreeFirstUse.py) and the [Restarts scripts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5fd7376c256563e28a944bc732c467e9a4c04c91/docs/reduction/scripts/three_grid_restarts.py#L195-L228) at 5fd7376c25. The two replays use the same C++17 and GMP setup as Restarts.

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRestarts.py
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRestarts.py --pilot
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeRestarts.py --rows 0 1 2 3 4 5 6 7 8 9 10
```

The first command checks 1,342 extra delay cases and all six conditional profile histograms. The pilot runs row 6. The last command prints each cell, splitting it by e. All entries below are ticks at 2³² per μG. Round the total of each cell up once, then sum the eight results. Round the zero-restart subtotal separately for comparison. The last column sums max(0, upper − booking) **per cell**. Of 88 cells, 61 still exceed booking. In row 2 the only excess is at date 4 and width 32, with 21,369 against 20,480.

| Row | Booked | Upper | Zero restart | Sum of excesses |
|---:|---:|---:|---:|---:|
| 0 | 32,768 | 2,595 | 2,577 | 0 |
| 1 | 155,648 | 114,062 | 109,351 | 0 |
| 2 | 1,769,472 | 1,640,028 | 1,534,878 | 889 |
| 3 | 12,939,264 | 13,238,094 | 12,131,310 | 368,104 |
| 4 | 65,605,632 | 72,488,120 | 65,122,102 | 6,882,881 |
| 5 | 250,982,400 | 297,003,681 | 261,808,993 | 46,021,281 |
| 6 | 771,915,776 | 964,040,121 | 833,934,616 | 192,124,345 |
| 7 | 1,955,004,416 | 2,581,426,622 | 2,191,661,342 | 626,422,206 |
| 8 | 4,251,205,632 | 5,861,636,914 | 4,885,771,107 | 1,610,431,282 |
| 9 | 8,036,491,264 | 11,525,590,227 | 9,425,725,899 | 3,489,098,963 |
| 10 | 13,591,900,160 | 20,007,445,487 | 16,041,517,321 | 6,415,545,327 |
