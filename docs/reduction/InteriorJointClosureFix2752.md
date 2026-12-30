# Replacement for InteriorJointClosure §3.4

Use this section in place of [§3.4 at 33de913e3](https://github.com/bramcohen/shrincsplus-ring-golf/blob/33de913e3/docs/reduction/InteriorJointClosure2752.md#34-finite-state-program-state-trace-physicaldate-and-whole-fiber-pay). Retain the descriptions, separation lemmas, selected cases and matrix inputs of §§1–3.3. The state and order corrections incorporate [the item 5 review](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f785a3a5dc/docs/reduction/OpenMathRefereeA2752.md) and [the order review](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f34b8da50/docs/reduction/InteriorOrderReview2752.md).

**Result.** The bill and J3 reserve are unchanged. The exact comparison uses 2,224,520,771 ticks. A single 257/256 allowance gives 2,233,210,306 ticks and leaves 6,023,742 below 2,239,234,048. The replay at the end checks these implications of the existing tick bound. The proof is on paper and uses the numerical hypotheses of the surrounding sections.

## 1. Program and trace

Fix a selected case (triple, endpoint, j) at load q from 4 through 28 and width u = 16·2^k. Write a = 4b for the start of block b, F = ⌊j/4⌋ for the first block and prev for the previous band threshold. A state has layer in Fin 12, change in Fin 13, flag in Fin 8, count in Fin 29 and one Boolean exceeded. This gives 72,384 states. Read blocks[10−b] at forward step b. A description x gives twelve vertices as follows.

* Use the layer number b and actual number c_b of centers at date 4b. Start with flag, change and exceeded zero. For b below 9 the side bit is one exactly when the unresolved mask differs from the quiet mask (the bit of j in F, zero elsewhere). Use zero in blocks 9 and 10. Set the next flag to twice the current flag plus this bit, modulo eight. Even a released unresolved slot participates in this update. Two final zero bits give flag 0 or 4.
* On the destination of b below 9 set exceeded iff prev = 0 or prev + extra k b is strictly below the exit count there. Set it false on the last two destinations. Mark precisely b below 9 with exceeded on the destination. Thus each trace remembers the mark even if two different exit counts give the same center count.
* The near choice has code zero for unchanged, 1+f for release or 7+z for compulsory arrival, with f,z from 0 through 5. The latter two affect slot j+1+f or j+1+z. If the affected block T is later than F, carry the code at vertices F < b ≤ T and zero elsewhere. A change inside F is consumed there. The ordinary forward operation in T has incoming code d and outgoing zero. In [ChangeSource.localOp](../../src/Uniform2752InteriorBandChangeCases.lean) its continuation is V. A waiting code uses old with plain operation, and zero uses plain. All changes finish before vertex 11.

Take trace x to be vertex zero followed by the eleven destinations. Set prog.count to the state count. Give mass binomial(u,q,c) = choose(q,c)·(u−1)^(q−c) to layer zero with count c ≤ q and other fields zero, and zero elsewhere. Thus summing initial mass at fixed count gives exactly the required binomial, including the zero cases above q.

Define final(s) to mean layer 11, change zero, flag 0 or 4, exceeded false and count ≤ 12. Give final states guard 2^200 times the strict physical terminal function of their flag and count. Give other states guard zero. Project to (change,flag,count) at b below 11 and on final states at b = 11. Use (0,0,0) for every other state at b = 11. Use the structural predicate even when a valid guard value is zero. This proves the unconditional terminal test for inactive states by nonnegativity at (0,0). There are 26 structurally valid final states.

## 2. Physical dates and scaling

Use raw nonnegative block weights of §4 below, summed over the local data giving the prescribed source and destination. Restrict each summand to consecutive layers b,b+1, supported changes, flags and counts bounded by before at each layer, correct side bit and exceeded update, and final(s') on the last transition. A destination removed by that last test had zero terminal factor. The restriction can only reduce either side cost and guarantees the original flag and continuation on every nonzero link at b = 10. Outside support use zero. For each active row write S = Boundary.scale b c_b = 16^max(0,c_b−centers b), where centers is 29, 7, then 4.

Use λ = 1 for exact first rates or 257/256 for the rounded envelope. Define prog_λ by dividing the raw program's outgoing weights at F alone by λ. Apply [physical_program](../../src/Uniform2752InteriorBandPhysicalProgram.lean) with Ends, EntryFit and MixFit from §3.3 and the projected address above.

* A zero row uses PhysicalDate.inactive. At an ordinary active row use its change source and the raw summand divided by S. The link follows from the forward change and flag rules. The cost bound is proved in §4.
* At F the incoming change is zero. Group the raw sum by alternatives, with rate equal to the near prefix weight times the first fee, and zero off support. Use the grouped physical envelope per alternative from §3.3, so rate ≤ λ·H_lit at the given flag and compressed count. Use rate/λ in PhysicalDate.first and the remaining raw step divided by S for each alternative. The mixture is linear in its rates. Its upper comparison thus applies to prog_λ with the original H_lit. Do not divide the separate physical steps by λ.

The unchanged initial, terminal and entry facts now give Checked with the two continuation channels. The product pathW has exactly one factor at F, so the raw product is λ times the scaled product, including paths of zero weight.

## 3. Fiber and independent coordinates

Fix a trace τ. Sum over all selected members with trace τ *before* bounding. Write price(x) for the double average of its mass. Our raw target is

    u^q · 2^200 · Σ_{x in the fiber} price(x)
        ≤ prog.init(s₀) · pathW(prog.w,0,τ) · prog.guard(s₁₁).

Empty fibers are immediate. For other fibers exchange the finite sum with both averages. The key exits are the adjusted physical exits. The destination mark above is exactly exitMarks on selected descriptions. Consequently [Program.trace_pay](../../src/Uniform2752InteriorBandTracePay.lean) will convert the product estimate to charge. This also handles unmarked traces without assigning them a positive fee.

Use Law.avg_draw and Law.avg_bucket_draw to expose independent Core, Vector11, Column and unused coordinates for target and helpers. Drop the unused coordinates by summation. At fixed cores keep precisely the path, role, position, contact and run predicates of §2, including the named near choice and date-44 parents of date-45 sites. Keep all mask tests on the vectors and the last-bit and minimal-guard tests on columns. The two latter averages factor at fixed cores. Near.sep45 puts the distinct active date-45 labels outside the centers and all guard offsets. Each requested last bit gives one factor 1/2. Pair it with its date-44 parent probability to obtain one full date-45 site probability.

For the guard expand its minimum set of h ≤ 4 helpers into injections of h ordered labels with weight 1/h!. Relax the selection test to the strict supply test on those coordinates, retaining all required minimality tests on the chosen tuple. Drop constraints on unused columns before summing them. For each ordered offset tuple Δ from J = {±512, ±513, ±1024} retain the corresponding position prescriptions in the core sum. On column coordinates only the target, c₁₁ centers and h distinct offset labels remain. Subtracting the target position translates its two successor levels by twice and four times that shift modulo 2049. These translations are bijections and preserve the supply test. The column factor for this tuple is therefore

    N_strict(c₁₁,h;Δ) / (1020^(1+c₁₁+h) · h!).

Bilinearity of strictConv distributes the h offset sums, giving N_strict(c₁₁,h) after summing Δ. Count ordered labels even for repeated offsets. The factor (g_flag/2048)^h comes from pricing the prescribed sites below. With 2^200 these terms sum to exactly the strict guard in §1.

In each block condition on the runs and arrival dates. Use one target rank and the distinct participating helper ranks. Unused ranks sum out. For c_b below the compression threshold and m below five extra arrivals use Core.pack and Core.masks, applying inclusion-exclusion on the sixteen subsets before rounding the resulting nonnegative exact-mask masses. The denominator with the four-bit draws is N·(16N)^(c_b+m+r), with r the compulsory indicator and N the block radix. In the remaining cases relax the mask probability to at most one and use Core.tail with its survival polynomial. Keep any mask-dependent weights inside the mask sum. The block word coordinates are independent, so these eleven local sums multiply at fixed boundary data.

## 4. Core sum and the order used to bound it

### Initial and first factors

Fix the mask tuple, center counts, exit counts, extra arrival counts, run shapes, guard offsets and selected monomials. Each block has c' = c + m + r − exits with exits ≤ c + m + r. Sum over the initial center set. The multiplier u^q leaves choose(q,c₀)·(u−1)^(q−c₀) and independent uniform noncenter owners outside the target owner. Sum the target's oriented near prefixes under their original law. Unchanged costs at most one. Release f has prefix f zeroes then a one of weight 2^(−f−1). Compulsory z has z+1 zeroes and one specified helper turn, of weight 2^(−z−2). These are the three FirstTerms.exact_mix contributions. The compulsory contact, when already designated by the near choice, is represented once with that same label. Its turn is already paid.

Use the unresolved slots before j, the first root j, and the unresolved slots after j except the released one. Adjoin the extra arrival sites and ordered guard sites. For a realized choice take the chronological prescription list of each helper. Split the transition bounds by distributivity into base, run-exit and excess transport terms as in [BandCover](BandCover2752.md) and [BandSchedule](BandSchedule2752.md). A selected root transport term joins its tail to the next prescribed head for that label. Keep the last-record test. An exit contribution is charged in the exit allowance. Do not charge that same contribution again at a forced head.

The selected edges define a configuration. Each tail is used at most once, each head has at most one predecessor, and the chosen monomials specify exactly the occupied root sites. Between ordinary root contacts the separation bound gives lag at least ten, while a root spans at most nine turns. Thus a successor root has strictly greater slot by order_of_lags. By the same separation a non-guard transport to an arrival respects the date order. Guard heads are terminal and the separate guard compatibility argument of BandCover applies. This gives model.ok. Pull the chosen edge factors into model.excess, keeping equality of the two labels as a constraint. For fixed configuration label assignment recovers all named sites. Keep the original multiplicities for ordered arrivals and guard injections.

### A prefix-measurable enumeration

Fix run identities by initial label or by arrival site, recording continuation, exit and survival, without assigning the free arrival labels. Include the compulsory contact in its physical date block. Run membership at a boundary is now determined by these fixed identities and the labels of preceding arrivals.

1. Sort all non-guard sites together by physical date. Break ties by the prescribed arrival order and by a.rank within first markers, completing the order by fixed identifiers. Keep different identifiers even on a tie. In each block of dates [a,a+4), apply the stable partition [BandOrder.reorder](../../src/Uniform2752InteriorBandOrder.lean). Move exactly ordinary contacts whose slot t satisfies j < t and a ≤ t < a+4 and whose date lies in this block to its end. Keep dates 44 and 45 in order and put the terminal guards last. This is a permutation of the configuration sites independent of the labels. It defines site by indexing that list.
2. Decorate with a compatible assignment to check the permutation. For a crossing on a tie, separation gives distinct labels. For a later crossed contact its date exceeds the earlier date by at most three and lies within three turns of the moved slot. The common frame from BandCover gives Framed.distinct, including crossings of first markers and arrivals. The theorem block_order therefore preserves each label's filtered list and its last record. No edge of lag at least ten reverses. The separate terminal guard order is unchanged, using separation at date 44 and Near.sep45. First markers stay in rank order even when other sites interleave them.
3. For each prefix and proposed label put w equal to zero if the extension admits no compatible complete prescription of this configuration and fixed run data. This existential test uses only the prefix. No renormalization occurs. If the empty prefix has no completion take all weights zero. Otherwise every nonempty positive prefix has a completion by the preceding extension test. On each compatible complete prescription every retained product is unchanged. Even configurations with no witnesses therefore define an order.
4. On a feasible extension use the equality indicator at a matched head, whose predecessor is already named. At a nonhead use the bound from the fresh and run-exit terms for that label. These are nonnegative majorants of summands in the per-label expansion, without conditioning on future completion. The previous label occurrences, active runs and relevant exits are known from the fixed data and prefix. Sum extra exit allowances over the recorded exits as in the site bill. Thus summing complete expanded products is bounded by Assignment.amount. The weight of the order at each index is priced by model.basic, so Assignment.charge holds by construction.

### StepBound and exclusion sets

At heads the single permitted label has weight at most one. At a nonhead with u·2^s ≤ 1024, equivalently s ≤ 6−k, initial separation and the short-exit exclusion give zero available hit mass. Use the zero instance of the single-label bound. For all remaining nonheads take B = 2048 and the rational value

    L = value (Rates.basic u q s)
      = max(q, q · 2048 · (ceil(u n / 2049) − floor(n / 2049)) / ((u−1)n)),  n = 2^s.

[Fresh.basic_max and fresh_cap](../../src/Uniform2752InteriorBandFreshBasic.lean) give L ≥ q and the single-label numerator bound L/q. This counts the union of all owner intervals less the excluded owner's interval. In [Scaled](../../src/Uniform2752InteriorBandLabels.lean) use base in numerator units, zero on excluded labels, extra with sum bounded by bill.exits, and d = bill.deduct. The resulting bound is (max(L−d,0)+bill.exits)/2048. Zeroing impossible extensions preserves each pointwise upper bound.

In each case the exclusion set is determined by the prefix. To justify exclusion take a completion of the particular extension being tested. Use [the exclusion lemmas](../../src/Uniform2752InteriorBandExclusion.lean) as follows.

* At an extra arrival omit the entering centers and the earlier extra arrivals in that block. They are distinct by the displacement and tie arguments. Arrival number l, counted from zero, therefore excludes c+l. At a pre-first direct or outer request the slot block's entering center labels are known. Its date is t or t+1, at most a+4. Apply Ordinary.excludes from a.
* At a first marker the earlier first labels are distinct and their number is its rank. Through a+10 exclude all entering centers too. Later through a+12 exclude the entering survivors through a+4. The fixed exit bound e leaves at least max(c−e,0) of these. The same exclusion applied at each earlier marker gives disjointness. Use first_exclusion with the first-marker freshness and rank facts from §2.
* At a post-first ordinary site, the slot block's ending labels are known. Every arrival of that block precedes it, either because its date is later than the block or by the stable partition. If s ≥ a+4 use Ordinary.excludes from a+4 since s ≤ a+12. Otherwise each ending label centered by s has a center date between a and s. Each remaining ending label has an arrival contact at r in [s,a+3]. Use tie separation for r=s, including a compulsory arrival, and the crossing frame for r>s. These are exactly the alternatives of ending_exclusion. Thus exclude all c' ending labels without using a future center as a past one.
* At terminal guards take the empty exclusion set since the deduction is zero. For flag 4i the guard row uses 4i+3 at date 44 in Rates.finish. The ceiling comparison follows from rates_of_cert, also packaged as [Cert.terminal](../../src/Uniform2752InteriorBandFinishRate.lean). It is an upper bound. For date 45 use the whole 45-step rate after pairing its last bit once.

### Assembly

Apply Assignment.compare. For live sites [physical_bill](../../src/Uniform2752InteriorBandPhysicalBill.lean) with the directional certificates pays the fresh, exit, first and transport terms. Apply the ordinary slot comparisons for pre-first direct/outer, priced_sel through 35 and complete on the end tree. Use Encoded.grid_sweep in the nontriple case and Frame.sweep with Direct.Payment in the triple case. This bounds the sum by the product of discounted ordinary slot fees, one first fee, the extra-arrival site fees and (g_flag/2048)^h.

For m extra arrivals the site fees include 2048^(−m). Extract the m required independent incoming bits once and divide the ordered sum by m!. Sorting dates leaves exactly the permutations within ties, giving the original per-date factorials. Equivalently use [Arrival.divisor](../../src/Uniform2752InteriorBandArrivalLaw.lean) = (2·2048)^m m! on the numerators, with law_bound for a distinguished extra and compulsory when already in the law. For m=0 take the empty product. Never halve L. The compulsory bit remains in the near mixture.

At fixed neighboring states sum the local terms over compatible mask, arrival and exit counts and the local choices of runs. Multiply the word bound of §3 by the four slot factors (unit at j and at a released slot), the arrival factor and, only at F, the first fee with its prefix probability. This defines the raw weights of §2. Take the sum over changes giving the same transition. Removing residual cross-block restrictions after the label comparison only enlarges a nonnegative sum. Finite distributivity over the eleven blocks gives the path product. Restore the ordered guard sum of §3 and the initial binomial to obtain the raw target.

For the local PhysicalStep.cost comparison, group by side, compressed destination index and mark. Write K and K' for the incoming and outgoing compression thresholds. The multiplier for the side cost is

    16^max(0,c'−K') / 16^max(0,c−K).

Below K with m < 5 this is the core row's outgoing factor. Below K with m ≥ 5 the denominator is still one and the tail estimate applies. At and above K use the full ratio with the tail estimate for every m. The unmarked and marked sums use the same restrictions as the physical row. This accounts for both scales exactly once. The program's raw weights contain no extra Boundary.scale.

## 5. Lean interface and replay

Divide the fiber bound by λ and use Program.trace_pay for prog_λ with fee price(x)·u^q·2^200/λ. Use [BandProof.bound](../../src/Uniform2752InteriorBandProgramSound.lean) at price/λ with the existing recurrent and evaluation hypotheses. Multiply back by λ on the rational sum. For λ > 1 the conclusion is the scaled comparison avg(sched) ≤ λ·kernelCost. The unscaled cost premise of sound_of_programs does not follow from price/λ alone. Restore λ once before final rounding as in [InteriorHandoff](InteriorHandoff2752.md).

No landed signature changes. The planned address, last-step support, site enumeration, prefix weights and local StepBound proofs change. Keep physical_program.terminal unconditional, PhysicalStep.link on nonzero support, BandOrder, Fresh, Arrival.divisor, BandProof.pay and the same matrix tables.

Run `python3 -IB docs/reduction/scripts/InteriorJointClosureFix2752.py` from the repository root. It checks all states, change paths, ordinary date ranges and order inversions, the live rate bounds, arrival divisors and single-scaling arithmetic. It does not prove the geometric or matching lemmas or recompute the underlying J3 tables.
