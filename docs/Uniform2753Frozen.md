# 2,753 bytes with the original few-time signature

The preferred pilot keeps all twelve Uniform12 blocks including the original (11,13,22;22) final block and its weights. The 2,049-wide geometry, owner search, K = 4,379, T = 98,791, 92-bit salt, alias counts and FTS tip settings stay fixed. The upper trees change. Existing lower calculations can keep running. The upper comparison and cost proofs have to be connected again before any claim of success.

## Parameters

| HT | Digits | Width | Cuts | Sum | Leaf calls | Nonce radix | Matching moduli |
|---|---:|---:|---:|---:|---:|---:|---|
| 0 | 21 | 54 | 0 | 436 | 1 | 8 | 124 512 256 128 64 32 16 16 |
| 1 | 22 | 43 | 0 | 396 | 2 | 3 | 78 512 256 128 54 32 16 16 1 |
| 2 | 21 | 54 | 0 | 434 | 2 | 8 | 90 512 256 128 60 32 16 8 |
| 3 | 22 | 43 | 1 | 397 | 1 | 5 | 524288 256 128 56 32 16 16 1 |

Use the three-tier digit schedule in [the leader analysis](Leader2754.md). A cut reduces one digit width by one. Use the 120-bit low field on single-call leaves and 119 on double-call leaves, each with the same radix 131 high field. The two single calls save two verification calls. Spend one on the sum increase and one on the new byte threshold. The resulting count is 597 + 1,663 − 2 = 2,258. The HT3 cut saves 412 key-generation calls and offsets the 559-call higher top fee. That leaves 380 + 412 − 559 = 233 calls.

The integer product has 0.0065227115 bits spare after rounding every path coordinate to a 104-bit low strip. Use full precision for the carried remainders and public top. All four combinations of short paths have the same product. Reserve 16 KiB more for HT3 buckets, taking them from the space for its lists. This leaves 962,528 bytes of list space and 2,048 bucket bytes unused there. It requires a layout change.

| HT0 root | HT3 fourth modulus | HT3 cuts | Signing reserve | Key-generation reserve | Spare bits |
|---:|---:|---:|---:|---:|---:|
| 124 | 56 | 1 | 977 | 233 | 0.006523 |
| 107 | 64 | 2 | 791 | 400 | 0.007217 |
| 114 | 60 | 2 | 624 | 520 | 0.005534 |
| 120 | 58 | 1 | 1,068 | 169 | 0.009845 |

All entries use the same lower construction. More reserve is better. The 107 row fills the resized bucket allocation exactly. A fallback uses the original sums (435,396,435,396), no cuts, a single call only at HT3, and roots 81,78,80. It leaves 320 signing and 88 key-generation calls. These figures are budgets in the mathematical pricing model. They do not measure elapsed time or establish a Lean result.

## Bounding the work before a match

Consider alternating draws from two independent uniform lists of length C with modulus m. Let X_s count matching pairs after s draws and let p_s = floor(s²/4) count all pairs. Stop at the first T matches or after 2C draws, whichever comes first. At each draw the opposite list has i entries and the next label is fresh. The conditional expected number of new matches is i/m, including multiplicities. Summing these expectations against the indicator that the draw is reached gives E[p_stop] = m E[X_stop]. This bounded stopping argument needs no assumption on the occupancy of a list at the stopping time.

Let G_s bound the work moment given the number of draws, using independent child work tapes as in [the cost model](Uniform2754Cost.md). Draw an upper supporting line L(p) = u + v p, v positive, through an edge of the upper concave hull of (p_s,G_s). The shortfall of G_s below the line increases to the right of that edge. On a draw that brings the number of matches to T or more, the overshoot is at most J_s − 1 where J_s is the new match count. If the cap ends the search before T, the overshoot is negative.

Choose an integer b ≥ 1. At steps with L(p_s) − G_s ≥ k m v we can absorb k additional matches. For each step choose any such k_s ≥ 0. Subtracting the shortfall at the stopping time and bounding the remaining nonnegative excess by a sum over all draws gives

    E[G_stop] ≤ u + v m (T + b − 1 + Σ_s E[(J_s − b − k_s)₊]).

The sum is unconditional. This is why each J_s in it can use the binomial law with i draws and probability 1/m. Each opposite-list size i = 1,…,C occurs at most twice. The first step with opposite size n+1 has p = n(n+1). The code checks the line gap there and uses monotonicity for subsequent steps. The prefix table charges twice for every size, including the final one. It rounds each update upward on a 2⁶⁴ scale. With Q_i(k) = P(Bin(i,1/m) ≥ k) and E_i(k) the expected excess over k, the increments are

    Q_{i+1}(k) − Q_i(k) = (Q_i(k−1) − Q_i(k))/m
    E_{i+1}(k) − E_i(k) = Q_i(k)/m.

Subtract cumulative sums of the same rounded terms to get interval charges. No independent subtraction of upper estimates is needed. Minimize over a few lines, thresholds and the old bound. The pilot uses no simulation for these final prices.

## Reproduction and open obligations

Run from this directory with assertions enabled.

    python3 -B uniform2753_smalltest.py
    python3 -B uniform2753_mixed.py
    python3 -B uniform2753_price.py

The first enumerates 216 small comparisons. The second reconstructs all 16 signing rows independently. The third checks the preferred profile again and the original-sums fallback. Both price scripts use the same [integer tangent calculation](uniform2753_tangent.py) and the rational ZR ceiling.

## What Lean establishes

[profile2753](Uniform2753Profile.lean) uses the same pooled limit of 6,237.8397285 μG and high-load limit of 2,732.58277 μG as the existing lower proof. It derives the final inequality conditional on the profile, lower prices, comparison and loss hypotheses. The projected room on the workbook is still conditional.

- [x] Count the four digit sets and connect [bijective ranks](Uniform2753Ranks.lean) to acceptance.
- [x] Check 36 finite list inequalities, including the two HT3 cases, and handle reduction of independent 119- and 120-bit limbs.
- [x] Combine [255 local charges](Uniform2753ListBudget.lean) and an explicit collision allowance per list. This step needs no independence between joins.
- [x] Compose the four installed rows with the [seven failure laws](Uniform2753Connection.lean).
- [x] Derive each local charge from a [fresh pair of lists](Uniform2753Fresh.lean) using [Lists.ofJoins](Uniform2753Joins.lean). Earlier coordinates can select the addresses. For a given prefix, if addresses repeat, the charged shortage event must be empty. The signer still needs a separate collision bound.
- [x] Check the [pair scan](Uniform2753Scan.lean) and [reduced-value collision bound](Uniform2753Clash.lean) on independent fresh reads. The [ordered pair calculation](Uniform2753Wide.lean) raises the cap from 32,768 to 46,340 examined entries per join by counting each distinct pair once.
- [x] Derive the original list allowance for a [network](Uniform2753Network.lean) with 255 priced joins and up to 768 deterministic joins, conditional on fresh reads and valid child inputs. The latter joins consume collision allowance even though their modulus is one.
- [x] Verify [all three layouts](Uniform2753Layouts.lean), including the shortened HT1 branches. [TreePrice](Uniform2753TreePrice.lean) adds the two child charges to the local charge. It does not require independence between different joins.
- [x] Prove that the [two-pass filter](Uniform2753TwoPass.lean) agrees with the full pair scan outside the charged collision event. The early lists must be included in the examined addresses.
- [x] Split [raw answers](Uniform2753Bits.lean) into unused and selected fields. The 120-bit definition agrees with the earlier implementation. [Raw](Uniform2753Raw.lean) covers the union of early and selected addresses, up to four times the child cap.
- [x] Build [parent reads](Uniform2753Source.lean) from disjoint tagged child domains. Early lists may depend on both child tapes. Each side can examine at most the child cap during the first pass.
- [x] Build the three [full-read reference sources](Uniform2753Reference.lean) and recheck the original per-row bounds. These examples start with empty early lists. The general construction allows earlier lists that obey the per-side caps and depend only on child tapes.
- [x] Recheck the [conditional final theorem](Uniform2753Installed.lean) with typed tree sites. It still assumes placement, the relation to observed failures, the lower prices and the comparison.
- [x] [Place the reference trees](Uniform2753Placement.lean) given injective placement data and a failure implication.
- [x] [Link the top scan](Uniform2753TopTransfer.lean) to the stopped charge, [prove the address mapping](Uniform2753TopSites.lean) and [supply the list schedule](Uniform2753Configured.lean) given an initial plan, fresh sites and stable leaves. The ninth level uses level code 1 and index 2,048 + i. The implementation must use this encoding or prove equivalence to it.
- [x] [Check all four byte layouts](Uniform2753Wire.lean) and [recover their carried digits](Uniform2753Carry.lean). Each layout has 180 coordinates including 36 path entries. Every valid vector fits 2,753 bytes. Each accepted byte string encodes back to itself for that choice of layout.
- [x] [Prove the top reader works in both directions](Uniform2753Reader.lean) for the selected layout. A successful read fixes the top quotient at zero-based index 139, the residue and the digest modulo 98,791.
- [x] [Connect physical receipts to the final price test](Uniform2753Evidence.lean) using the existing execution evidence. The theorem takes actual executions, measured evidence, placement, two prices, the ideal mean comparison and the relation of exceptional events to the paid scan. These hypotheses remain obligations for the concrete program.
- [ ] Exhibit the actual signer’s placement, prove that its early lists use only the allowed coordinates, and identify the concrete scan order and stopping tests with the checked model.
- [ ] Instantiate the owner bound, placement and parsing maps, including the carry codec and failure implications.
- [ ] Close the outstanding lower prices and upper comparison, including the key-generation and loss bounds.
- [ ] Verify machine layout, byte encoding, call counts and the 550,600-cycle limit.

Run each stem with `bash alias29_test.sh Uniform2753<stem>` after building its existing project imports. Dependency order is Bridge, Gate, Fold, Counts, Ranks, Rows, Forest, Connection, CapCheck, CapSound, CapBlock0 through CapBlock5, Caps, Residues, Reduced, ListBudget, Profile, Fresh, Joins, Scan, Clash, Wide, Node, Network, Bits, TwoPass, Raw, Tree, TreePrice, Layouts, Source, Installed, Reference. The scripts `uniform2753_bridge.py`, `uniform2753_fold.py` and `uniform2753_caps.py` regenerate the numerical sources. Only regeneration of the counting proof needs the pinned upstream checkout described in the fold script.

## Shortened HT3 branch

For the 124/56 profile the long path uses child caps 7,183, 1,492, 543, 263, 180, 144, 140, 13 and five leaf entries. The shortened branch uses 14 in place of 13, skips the 140 stage and supplies 144 pairs. With 13, removing two entries from one side leaves 143 pairs. With 14 the corresponding product is 168. Five leaf entries still suffice because 5 × 3 = 15. Charging all 256 slots on the shared level for 14 entries uses an extra 256 × 2 × 24 = 12,288 bytes. The pricing replay still returns a top increment of 559 for both call budgets.

[emptyBound](Uniform2753TopScan.lean) proves the full candidate scan has an empty-list probability at most 2⁻¹³². It runs the original two-phase scan definition on the 411 new joins, with modulus 56 in place of 64. [The local rate proof](Uniform2753TopLocal.lean) applies the reduced-input bounds to the single-repeat case. [The composition lemma](Uniform2753TopCombine.lean) combines the count over tagged left and right inputs with the child failures. The total is 717 units of 2⁻¹⁴² against an allowance of 1,024. The spare units are internal to the top scan. They do not increase the μG allowance.

## Tree accounting

| Schedule | Offers | Joins with a match-count charge | Other joins | Collision groups |
|---|---:|---:|---:|---:|
| HT0 | 898,520 | 255 | 256 | 511 |
| HT1 | 1,090,041 | 247 | 744 | 991 |
| HT2 | 1,328,199 | 255 | 256 | 511 |

For modulus one, every pair matches. The checked cap product suffices and the match-count charge is zero. Each join still pays up to 2⁻⁹⁶ for collisions, so even 1,024 groups cost at most the existing 2⁻⁸⁶ allowance. The largest child cap is 10,988. Examining two lists in each of two passes gives at most 43,952 entries. These are upper bounds on counts, not measurements of signing time.

Use `python3 -B uniform2753_replay.py --check` to see pending jobs, then omit `--check` to run them. The script checks hashes, log status, local build products and import order for the 2,753-byte modules. It assumes the prior imports are current. The `--all` option replays every 2,753-byte module. [Levels](Uniform2753Levels.lean) and [Compact](Uniform2753Compact.lean) supply the three lower trees. The old expanded trees are retained for [the equality test](Uniform2753Parity.lean) only. The two scripts `uniform2753_layouts.py` and `uniform2753_sources.py` regenerate that test. See [shared proof notes](Uniform2753Reuse.md).

## Pooled calculation

[Budget](../src/Uniform2753Budget.lean) checks arithmetic conditional on the five lower-load inequalities and the higher-load inequality. The selected upward-rounded prices leave 584.629566 to 584.629567 μG. The current point forecast uses finer arithmetic and leaves 584.629948 μG. Neither figure is a certified surplus. A change in any price can be offset elsewhere subject to the full sum and the separate higher-load cap.

[Sampling](Uniform2753Sampling.lean) gives the failure bound for the uniform site draw. [Transport](Uniform2753Transport.lean) transfers it to an experiment given a distribution-preserving projection and an implication for exceptional events. [Driven](Uniform2753Driven.lean) applies this bound to the receipt theorem. [Reads](Uniform2753Reads.lean) suffices to justify the stability requirements when the leaf and root computations respect the stated query restrictions. The machine still needs to be related to these computations.

[Families](Uniform2753Families.lean) allows an entire family of rows to use one injection selected from the original tape. Replacing one row preserves the parameter map and every other row. [FamilySite](Uniform2753FamilySite.lean) applies that lemma to the reference search for each of the three lower trees. These are sufficient hypotheses. A machine implementation must establish them or supply the more general placement data directly.

[Assembly](Uniform2753Assembly.lean) builds all four sets of observations from families of addresses. Each family provides its own address injection and an argument that replacing those addresses leaves its parameters fixed. It includes the owner row as well as the three lower searches. The check still needs the actual read sets from the implementation.

[Pooled](Uniform2753Pooled.lean) uses the sampled input directly for both the row families and the top run. It removes the extra distribution-matching hypotheses in the general theorem. The bound remains conditional on the price inequalities, the execution receipts, the installation comparison, and the success bound on runs where the search succeeds. It does not establish those facts for an implementation.

## Storage schedule

[Storage](Uniform2753Storage.lean) checks the first three search shapes against the per-level capacities, including both endings of the second tree. At the end of the schedule, the long branch joins two tip lists and the shortened branch has already reached a tip. The byte calculation includes both lists. The final tree moves the boundary by 16 KiB.

| Tree | Entry bytes spare | Bucket bytes spare |
|---|---:|---:|
| HT0 | 91,104 | 8,226,880 |
| HT1 | 11,520 | 8,216,352 |
| HT2 | 4,608 | 8,262,240 |
| HT3 | 962,528 | 2,048 |

These figures describe the proposed layout. Actual address calculations and memory accesses remain separate obligations.

[Regions](Uniform2753Regions.lean) places the second sorting workspace immediately before the bucket table. Both starts move left by 16 KiB for HT3, preserving capacity for 22,528 pointers and alignment to 4,096 bytes.

[Retained](Uniform2753Retained.lean) charges the checked load-three price of 0.350957700 μG once and accepts either a direct or a shared upper bound at every other index. The sum is compared with the combined warm and terminal allowance. This permits a redistribution without proving the original estimate at each load.

## Faster late schedule

[The comparison script](uniform2753_tail.py) checks all three widths against the previous table and preserves the earlier replacements at loads 4–6. The detailed threshold changes from four to three at loads 20–28. In units of 2⁻²⁰ μG, the old subtotal is 670,571,973 and the increment is 39,172,986. The proposed subtotal is 709,744,959, leaving 160,464,325 for residuals inside the existing cap of 870,209,284. The workbook charges the entire cap once. Neither the residual estimate nor timing samples establish the price inequalities.

[TopStorage](Uniform2753TopStorage.lean) checks the top layout by converting the actual top scan tree into the common shape. The six-bit label takes only 56 possible values. The proof checks that range against the label function before applying the shared storage test.

[Tail](../src/Uniform2753Tail.lean) proves the revised subtotal and the room for residuals by integer arithmetic. [Early](../src/Uniform2753Early.lean) and [ThroughSix](../src/Uniform2753ThroughSix.lean) connect the first twelve prices to this table. The remaining inputs to `fromSeven` are the 66 pairs of widths and loads above six and a bound on the sum of their residual allowances. For load six at width 16 this uses the verified full calculation. The smaller calculation is a separate replacement candidate.

[LatePool](../src/Uniform2753LatePool.lean) allows a single rational bound for the residual sum above load six. The available residual amount is the late price in ticks less 709,744,959. It can move as the late price changes. [Invoice](Uniform2753Invoice.lean) uses this result and the retained price theorem to construct the five inputs required by the pooled theorem. The bounds on three roles, complete and incomplete cases, the remaining late rows, residuals, and retained terms are still premises. The high-load inequality and execution receipts remain separate.

[FourthPaid](Uniform2754ChainFootprintFourthPaid.lean) checks the same 8,189,112 ticks at load six and width 16 using 21 earlier rows plus shared final-date calculations. The main aggregate still uses the prior checked version. The trial with fewer imports is tracked separately.
