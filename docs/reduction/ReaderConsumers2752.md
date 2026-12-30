# Single-measure consumption order

Checked main b138cadb5. **Only the path through residual_blocks needs stronger generality.** Add population variants and leave the old results callable. The measure supplies the existing tag, price, path and transfer interfaces by projections. There is no need to thread μ through the top-level statements.

## 1. Population signatures, independent of the physical construction

In Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed take H=2^128, B=H², C=card Ω₀, f=floorQ and N=Q−6. Replace the two pointwise hypotheses by

    ∑ω,a,s ind (I ω a s) ≤ CB/2^1500 + 119808 f ∑ω,a,s Kc ω a s
    ∑ω,a,s ind (L ω a s) ≤ CB · 6Nf².

Keep hKb pointwise, hε unchanged and all conclusions unchanged. The old premises imply these by summation.

1. Add residual_pop alongside [residual_blocks](../../src/ReaderSupply2752.lean#L232). The [donor at 23348c9ae1](https://github.com/bramcohen/shrincsplus-ring-golf/blob/23348c9ae1/src/ReaderResidual2752.lean#L560) already proves this from residual_sum. Extract the lemma alone if placing it here. The donor imports ReaderGrid2752 and would create a cycle upstream.
2. Add installedPath2752_pop beside [installedPath2752](../../src/ReaderPath2752.lean#L93). Replace lines 125–131 as above and call residual_pop at line 163. Keep the pointwise budget and already summed eD,eM,eA.
3. Add installedPath2752_place_pop beside [installedPath2752_place](../../src/ReaderGridP2752.lean#L69), changing 128–134 and forwarding to the new path theorem at 140–142. Keep coupled_gridP. This is the required placed route.
4. If supporting the parallel off-gate route, do the same at [installedPath2752_gates](../../src/ReaderGrid2752.lean#L138), lines 197–211 with coupled_grid. The donor's gates_pop alone does not supply place_pop. Alternatively put all new variants downstream of both grids. No landed caller of either wrapper needs migration.

## 2. New suppliers on one draw

* Construct the finite weighted pre-exchange leaves of [49f302d5c9](https://github.com/bramcohen/shrincsplus-ring-golf/blob/49f302d5c9/docs/reduction/ReaderMeasureProof2752.md), using one D, signer, secret encoding, coins and tape. Prove source representation, CM, PM retaining ρ, FF retaining ρ and placeT on that draw. Keep the source key (ρ,(sk,y)) distinct from the installed destination.
* **For pricing project out the low salt starts too.** Line 144 draws r before line 206's pre-selector prefix. That prefix can satisfy Tags but retaining r in a tag fixes a coordinate sampled by [atomLaw](../../src/Uniform2752ReaderAtoms.lean#L53). Marginalize r, options and fair tape. Retain private coins, high 164 salt bits and independent source placeholders. Attach the grouped selector to get T.B. This uses that the source key, row mask, panel and selector law ignore the low starts, as in [ReaderPreparation](ReaderPreparation2752.md). Draw the same r back as part of obs=(r,Hopt,d). For a live tag b over k the joint mass at atom v is T.w b times atomLaw(v). Tags.rect gives the equivalent conditional count at k. No independent second draw on the path.
* **R4 instantiation for the transcriber.** Set Y = (↥D → Ans). Use the dependent sum Root.Leaf over (raw,key), then coin, then Block.Z for that root and coin. Instantiate the coin and block tree with the projected law above. Retain the high salt parts, private coins c and the independent y placeholders. Assemble y : Y on the source coordinates. Marginal constrains only the pushforward to (raw,(key,y)). It imposes no distributional identity on the physical destination or its exchange. Sum out the low r_m before Leaves.tags attaches sel. Prove the conditional observation count separately from the factorization into starts, options and tape. Prove CM, PM and FF on the full draw before projecting to this interface.
* Use CM to clear exterior and conditional denominators separately before the suffix, giving Ω₀=E₀×Tp N. The copy projection β has multiplicity CB μ. Set ε=lostMass F T. Counting unusable copies gives hε and GridBounds.count. On the usable subtype supply common Δω,dω,tω,xω and the placed gate per pair with hΔ,hk. Use the weighted fibre estimate on μ and transport by β for eD,eM,eA. ReaderLiveFees2752.fibre_hits can stay uniform.
* Use FF and [exchange_fill / exchange_sum](../../src/Uniform2752ReaderExchange.lean) on usable fibres, identity elsewhere, then PM. Transfer the failure-filtered win with the actual coin prefix. Combine the installed mean with [Log.retained_transfer](../../src/Uniform2752ReaderLogAssembly.lean#L34) given completeness and coverage. This supplies transfer. Use the original suffix on the service side.
* From that same population use the donor's hI_of_vp_fibers on deleted **destination** tuples, hL_of_tapes on **source** tapes with exchange recomputed, and hKb_of_markers at each ω. Supply Clear-guarded Fits, lastWriter, hIL, StepsOff and signal. The new place_pop yields GridBounds.path with T in the path statement instantiated by fee.

## 3. Existing consumers

For each default b₀, use [Log.walk_price](../../src/Uniform2752ReaderLogPrice.lean#L42) with WalkTest and the conditional atom counts, sum over keys using rep, then [priced_source](../../src/Uniform2752ReaderPriced.lean#L34). Alternatively use [source_counts](../../src/Uniform2752ReaderSource.lean#L31) directly with the joint counts and local calm bill. Both give GridBounds.source. Uniform2752ReaderPopulation handles launch credit, not the two residual hypotheses.

Pass count, source and path as [GridBounds](../../src/Uniform2752ReaderGrid.lean#L33) for every b₀ and supply transfer separately to [Log.physicalReader](../../src/Uniform2752ReaderLogAssembly.lean#L109). Its preparedReader already uses grid_top. Keep these signatures, Leaves, Tags and grid_normalize intact. This landed wrapper specializes to SignerLog.sub. A distinct capped submission needs its own program-specific adapters or a generalization with the matching domain, coverage and service facts.
