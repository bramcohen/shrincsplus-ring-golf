# R2. Root-child bucket counts under adaptive packet selection

This supplies the probability step of [ReaderShortListsLog2752](ReaderShortListsLog2752.md) §§3.1–3.4. Fix the exterior, address, draw split and layer throughout. Write J for the replaced block, Q for sp.N, A for the 256-bit answer type, and c for the fixed root-child capacity. The implementation uses rowChildCap as described in [R2Enlarged2752](R2Enlarged2752.md). The oldChild variant below is an alternative for comparisons restricted to that prefix.

## Claim and necessary qualification

The physical count up to the first stop is dominated under a coupling by a count on c independent slots. The latter has binomial law for each fixed side and residue. The former need not have binomial law. For example, ask one fair bit and ask a second fresh bit only after a one. The number of ones seen has mass 1/2 at zero, versus 1/4 for two independent bits. Even conditioning on completion forces the first bit to be one. Thus the proof must include the event of reaching a query in the comparison. No probability is divided by the chance of completion.

## A finite permutation

Use a deterministic array of T scheduled slots, in postorder. Each site owns its maximum number of slots, including all unused positions. Allocate two slots per double tip nonce, in order, and one per unary output or join. A child list used to choose an operand is computed entirely in an earlier slot interval. At a join, enumerate the alternating discovery list from the two child lists, and use its kth ordered pair for slot k if present. The header, index of the node, and order within its interval are fixed independently of the answers. If the next computation is unavailable, leave its slots inactive. It is harmless to finish a disjoint subtree after an earlier failure, provided that failure is retained. In particular an optional demand for the kth output of an eagerly computed child need not be decided by the time its slot is visited. Compare the demanded prefix to the eager list afterwards.

Let ask t w be the optional nondraw coordinate at time t with slot values w. Require Causal ask, meaning equality on s < t implies equality of ask t. This holds by the schedule above. The selection test cannot inspect the output it is about to produce, even if that output would trigger a twin. Nonces distinguish first calls, the return-query header separates second calls, and the site and degree distinguish different joins or unary maps. Within a unary map, the preceding list has passed the duplicate check. Within a join, disc visits each matching index pair at most once, and both input lists are duplicate-free. Hence two distinct issued positions have different ordered operand payloads. The owner ring and owner root packets encode both 129-bit endpoints. Subsequent heap joins use two 128-bit labels. See [R2Packets2752](R2Packets2752.md) for the precise domains. These are precisely the disjointness and injectivity requirements in SignLogCapNondraw2752. If an earlier failure precludes freshness, count the earlier failure and make no assertion about subsequent physical calls.

Split the uniform input v by sp.equiv into (z,d) with z : Q → A and draw table d. Adjoin a uniform pad p : Fin T → A. In increasing t, if ask t on the current pad is some q and no earlier slot asked q, exchange the contents of nondraw cell q and pad cell t. Otherwise do nothing. Each step is an involution. Indeed the swap leaves all pad cells before t unchanged, so by causality it preserves the entire list of questions through t, hence its own guard and coordinate. Compose the steps and call the result (z',w). The required bijection is

    (v,p) ↦ (w,(z',d)).

At a fresh t the nondraw cell still contains its original value z q. No later step changes w t or its earlier history. Thus FreshAt ask t w q implies w t = z q. This is exactly Orders.coupleEquiv_fresh from SignLogCapSlotCouple2752. It holds simultaneously at all slots. Induction through the first failure now gives the same issued values, including the failing one. In the existing RootModel formulation this induction is raw_coupled_eq, with causal and always_fresh. The permutation gives the unconditional uniform law on the full tape w even when the number of active slots is random.

## Pointwise domination and price

For side b let s_b : Fin c ↪ Fin T be the fixed output slots of root child b. The enlarged schedule uses RootModel.childSlots. The old alternative uses oldLeftSlots and oldRightSlots, since oldWidth and oldChild agree by cases. For each demanded index k < c the label has residue label120 m (w (s_b k)) by slot_entry and label_mod_left or label_mod_right. A 257th append attempted at an occupied residue counts the prospective record as well. The indices of these 257 hits give 257 distinct elements of the corresponding filter on Fin c. Stopping earlier, alternating between sides, or omitting unused indices can only delete hits. This is an injection of witnesses for overflow into the full slot count, with no monotonicity assumption on the adaptive query addresses.

For a fixed b and r < m the indicators on the full tape are independent because s_b is injective. No independence between sides, between different residues, or between overflow and any other event is used. Set p₀ = 1/m + 2⁻¹²⁰. Each one-slot probability is at most p₀ by counting the low 120-bit representatives. Refreshing the next unused coordinate preserves the preceding product of factors 2 raised to the indicators. It multiplies its expectation by at most 1+p₀. Starting at 1, Markov at 2²⁵⁷ and a union bound give

    P(overflow) ≤ 2 m (1+p₀)^c / 2^257.

The implemented bound uses slot_bucket_le on M.childSlots with c = rowChildCap. On good roots RootModel.ovf_transfer sends overflow to this event. On bad roots old_transfer covers the failure separately, including failure of an eagerly evaluated child. The old-prefix bound follows from the same calculation by monotonicity of the power for bases at least one.

| Layer | oldChild | c | m | ceiling |
|---|---:|---:|---:|---:|
| Owner | 9667 | 12250 | 128 | 2⁻¹¹¹ |
| HT0 | 10611 | 11800 | 124 | 2⁻¹¹² |
| HT1 | 9270 | 9270 | 78 | 2⁻⁷⁹ |
| HT2 | 10988 | 10988 | 90 | 2⁻⁷⁴ |

For HT exponent e in {41,46,52}, JoinTails.any_short_le charges 255·1023 / 2^(e+10). The difference to 2^(-(e-8)) is 1279 / 2^(e+10). The repeat cost is at most 2⁻⁷⁹ from 2^40 pairs with 119 low bits. Even at e = 52, the total 2⁻⁷⁴ + 2⁻⁸⁷ + 2⁻⁷⁹ fits inside that difference. For Owner the stronger join cost 39·1023/2^46 leaves 39/2^46 of slack in 39/2^36, which covers 2⁻⁷⁹ + 2⁻¹¹¹. The separate 2⁻⁸⁶ and 2⁻⁸⁰ allowances are unnecessary. The incremental price is **0 uG**.

## Implemented connection

R2Enlarged2752.fullCoupling and flagged_bound lead to R2Price2752.reader_upper and reader_owner. The HT proof upper_sharp calls JoinTails.any_short_le on the draws of Fixed.cover. R2Payload2752.wireLists transports the enumeration to the canonical little-endian decoder. R3uLive2752.machineLive constructs LiveRow from UpperModel.model and the paid atom embedding. Under Good and absence of ovfOf, Upper.model_lists builds the catalog and the demanded prefix. Catalog.start and Predicts.ordered give the successful physical traversal through installed_no_miss. This excludes a zero in the absence of eager flags directly, without assigning any conditional law to a physical prefix. R3uFacts2752 requires a completed-run record for each abstract zero. Owner execution is a separate obligation.

## Alternative old-prefix route

The constructors oldBucket, upperOfCausal and ownerOfCausal and the theorem prefix_overflow_le are independent alternatives. They are unused by machineLive. In particular prefixOverflow requires rawPhys = some (x,y), so prefix_overflow_le alone does not cover an eager child failure. To use the old route, first cover such failures separately. The old constructors also require the stronger repeat bound in UpperEvents or OwnerEvents. The 2⁻⁷⁹ estimate above is for the enlarged route only.

In Uniform2752.Reuse.Mask.LogRows use Bucket l T with overflow the existential slot filter above and bound against allowance l. For any event E on Tape T, a Causal ask and a proof

    ∀ z w, (∀ t q, FreshAt ask t w q → w t = z q) → output.short z → E w

supply Coupling (J → Ans) (Tape T) (failsOn sp output) E by the permutation above. Its Pad is Tape T and Rest is the product of the remaining nondraw table and the draw table. Set E to events.event bucket.overflow. This fills UpperInput.coupling or OwnerInput.coupling in Uniform2752ReaderShortCoupling. UpperInput.lists applies Coupling.bound then UpperEvents.bound in Uniform2752ReaderShortBudget, which calls any_short_le directly. OwnerInput.lists uses OwnerEvents.bound. The field Cover.other_le is unnecessary. The deterministic joins, repeats, remainder and correspondence between demanded list entries and the modeled slots remain separate inputs to this connection.
