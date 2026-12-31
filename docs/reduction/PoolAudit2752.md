# First pass on pooled Interior and the Retain invoice

| ID | Stage | Owner | Evidence | μG | Layout B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.PA | 2 | astra-w17 | Three source and algebra audits below | 0 | 0 | 0 |

Incremental audit costs only. Read upstream at cee444f0a, HM1Balance at
f2a8c055ff, the pool interfaces at e575700e6 and Retain at 323a9ce1b.
No build or performance credit.

## InteriorPool at b559d0b073

| Claim | Verdict | Note |
|---|---|---|
| Where the proof may switch | Pass | InteriorFoldRoute.joint_of_route and joint_of_choice name caseX. InteriorBandAssembly requires xOf. InteriorFoldRows.joint_of_rows instead takes hcs at each k,i for the entire weighted event. joint_fold uses that same interface. The new route must bypass the first three obligations. |
| SecurityClose consumer | Pass for images2752_low_bill | Take J = 4271/2. The joint input is totalCost exactRows ≤ J. No rounded case value occurs. The separate images2752_low_bill_of_ticks requires 2²⁰ times that cost ≤ 2224520771. The general cap permits 2239234048, a difference of 14713277 ticks, so this audit gives no such stronger bound. |
| Cover to pair | Pass conditionally | On interiorD ∧ A the schedule sum dominates one by dom. Elsewhere it dominates zero by pos. Average twice and commute finite sums. The denominators agree across groups. Apply paid then W_nonneg and cap as in pair_pooled. Each group payment must still be proved on the true contribution. |
| Common prefix | Pass for the cited construction | In InteriorFold.py value, b < j div 4 gives 4b+3 < j, rel = 4 and no local changes. The first mix clears pending changes. Both exit thresholds use the fixed e and previous. InteriorPrices.py rates uses t and t+1 for t < j. Neither reaches j+10. Their nonterminal donors have index at most t+1−10, hence selected by the same earlier rules inductively. The arrival sites themselves are also earlier than j. |
| Existence and order of children | Pass with checks | For 1 ≤ j ≤ 27 the first block is at most 6. Earlier blocks use flags 0 through 2^min(3,b)−1. Both shifted children occur in the next domain. Shift and mask preserve bit inclusion, and the odd child adds bit zero. Thus the fallback in InteriorBandValue.advance is unused here. |
| Linearization | Pass with checks | Require both injected components and every aligned nonnegative coefficient to increase under flag inclusion, absent entries zero. Then L ≤ R and l ≤ r. advRow adds ((a+x)L+(b+t+y+z)R, a·l+(b+t)r+xL+(y+z)R). Ordered nonnegative inputs and coefficients give ordered outputs. Source addition and division by common positive d preserve this. Each exact continuation selects the same right child, ties allowed. |
| Pool before rounding | Pass | Sum the unrounded prefix recurrences with the same matrix. A case contributes zero above its injection and its bounded source at injection. For x ≤ v and natural M, each Mᵢⱼxⱼ ≤ Mᵢⱼvⱼ. For natural A and d > 0 the remainder of A+d−1 modulo d is at most d−1, so A ≤ d·ceildiv A d. This gives step_upper after casting. |
| Downward induction | Pass | At depth start with src above X. From any natural accumulator above X at b+1, step_upper plus src at b bounds X at b. This is hornerDown, including depth zero. The nonnegative initial weights in Pool.pay preserve the inequality. No domination of a sum of separately rounded certificates is implied. |
| Adoption | Conditional | Common operators, injection bounds, order checks and the physical schedule cover are still required for every participating group. A single successful pilot cannot establish these for all loads. |

## InteriorSix at 5ee0239c09

| Claim | Verdict | Note |
|---|---|---|
| payMax | Pass | For l = r all three terms share l. For l < r the last term uses r and combines with b·r. Otherwise it uses l and combines with a·l. These are exact natural identities. |
| advSix | Pass | In InteriorBandValue.advRow the fresh term uses the first components in both outputs. Evaluate it once. Apply payMax independently to those components and to the second components for the two inherited terms. Addition associates and each fold step agrees for every accumulator. Opposite orderings of the components are allowed. |
| Work count | Pass as an upper bound | Three calls cost at most two coefficient products each instead of three each. Ties use one. 38008668·6 + 8083270 = 236135278. The difference from 391919734 already includes prefix sharing. This is a count of products, with no kernel timing conclusion. |
| Finite cross-check | Pass | Exhausted all 3¹⁰ = 59049 tuples of six coefficients and four child values in {0,1,2}. Both components agree, including the ordered formula above whenever L ≤ R and l ≤ r. |

## RetainInvoice at 4cdd84ca3c

| Claim | Verdict | Note |
|---|---|---|
| installedWindow and permitted | Pass | Copy all seven fields. TenCaps.tagAt tests tier 1 then 2 then falls back to tz. Twice the erased budget grows in each branch. The new tag cannot be 3, discharging the exceptional implication. |
| billFlag | Pass | JointOwnerFlag22.legalFlag keeps the hot, warm, cold and combined constraints. Only six permitted implications change. JointOwnerBookMenu.billFlag adds the same bound on cold according to d. |
| Supremum | Pass | WideMenu.entry reads k and upperProfile. JointUpper.upperProfile reads counts k,x,y,z and the date test, with identical E,L and flags. Hence each old candidate retains its value in the enlarged filter. Finset.sup is monotone here, including the empty filter. |
| Arrival multiplier | Pass | ShiftRow.rowWeight uses the same j, split into j mod (q+1) and j div (q+1). Apply JoinedAge.Gate.word_eq separately to each window at Event.width i and date 7. The guard and powers of 4096 and 23120 agree. Natural multiplication and the common sum preserve order. |
| Terminal premises | Pass | ValidTags supplies all three empty-bucket implications for budget_eraseThree_le_bitTag and the hypotheses of joinedWord_le_bitLift. Then use budget_eraseThree_bitTag_le_maxTag and joinedWord_bitLift_le_tagless. Transitivity gives both retain_walk_sandwich terminal bounds. |
| Modes and price | Limited as stated | Both fst values work. The positive-horizon two-mode bridge and the numerical WalkBill replay are separate obligations. No numerical increase follows from the terminal inequalities alone. |
