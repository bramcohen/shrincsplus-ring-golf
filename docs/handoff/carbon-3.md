# Carbon-3 Live Handoff — Stage-Coupling Premises `hcouple` (`CERT.3.2.6.1–4`)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-stage-coupling` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Active Assignment**: `CERT.3.2.6.1–4` stage-coupling premises `hcouple` (`Owner` `s = 0` with `b = 1`; `HT0/HT1/HT2` `s = 1, 2, 3` with `0 ≤ b ≤ htResidueDensity`) against `origin/bramcohen/neon-1-moment78` @ `4c3706104e` (`src/SignLogCapMomentStages2752.lean`) and `origin/bramcohen/opus-d1-moment-tail` @ `de2d11ae25` (`src/SignLogCapMomentTraceData2752.lean`).
- **Status**: **Stage 1 complete and pushed** (`docs/reduction/Carbon3StageCoupling.md` §Stage 1); **Stage 2** (complete Lean-ready worked proofs + executable falsifier `tools/falsify_stage_coupling.py`) **in progress**.

## Stage 1 Key Findings for `primary`, `neon-1`, and `opus-d1`

1. **RHS Formulas & Constants**: `SignerFreshArrays2752.md` (`d1b8ba14b0`) and `SignerHTPrice2752.md` (`a99b5562b3`) match all four `hcouple` RHS bounds in `4c3706104e:src/SignLogCapMomentStages2752.lean` **verbatim (`0` formula/constant discrepancies)**, using `N = Alias29.Shortage.Node`, `V = Alias29.Shortage.Ans`, `π = merkleNodeOf`, `res = rsd` (`Alias29.Shortage.bal_rsd`), `acc = Draw.accept 0 c₀ screened` (`c₀ := 0` fallback on empty fibers, exact mean `(KH * NSs) / Tt` by `Uniform2752DrawCount.screened_card`), and `b = htResidueDensity` for `HT0..HT2`.
2. **Concrete-Trace Conditioning & Cylinder Requirements**:
   - **Keygen `(tree₀, mark₀)` conditioning (`20270101T192845Z-e97fa8b7e5`)**: Because `(tree, mark)` read keygen / top-tree witness queries $S_{\text{key}} \subseteq D$ not all in sign-only `readAt i`, `hcouple` must be stated under an outer keygen cylinder $\text{Cyl}(S_{\text{key}}, v_{\text{key}})$ (`transcriptKey g = c_key`) fixing `(tree₀, mark₀)` and `SaltWire.seed entry` (either conjoined into the fiber at constant `(fun _ => tree₀, fun _ => mark₀)` or included in an extended transcript `(c_key, c)`). Keygen/`common` packets are header-disjoint from all fresh HT2/HT1/HT0 and Owner search packets, so `hcouple` holds with identical RHS constants under **both** options `opus-d1` and `neon-1` are evaluating.
   - **Stopping times**: Requires `hcov`, `Saved`-locality on `S_key ∪ readAt i`, `st.{tScan, tHT2, tHT1, tHT0}` being stopping times of `runAt` (`cutTime i ≤ tScan`, `readBefore tScan ⊆ readAt i ∪ {q₀}`), and `succ{3,2,1}` measurable at `tHT{2,1,0}`.
   - **Stage 3 (`E₃`) fresh-reply sub-fibers & post-setup sub-cylinders**: Unlike `d₀, d₁, d₂` (which fix `trScan` and hence `g q₀`), `E₃` allows any `a = g q₀` with `PhysSelect.kind mark₀ fs a = .fresh w`; partitioning $E_3 = \bigsqcup_a (E_3 \wedge g(q_0) = a)$ gives single-place cylinders and sums back without changing `hstage3_of_coupling`'s signature. Within each stage cylinder, exposing setup up to search entry $t_{\text{entry}, s}$ (`≤ setup_s` blocks) fixes Owner row-2 `Bases` even when WOTS/setup words were previously read.
3. **Existing `main` Reuse**:
   - `SignLogCapSlotCouple2752.coupleEquiv` (`src/SignLogCapSlotCouple2752.lean:168`) generalizes in ~45 LoC to site-indexed `ordinalCoupleEquiv` + `expect_ordinal_coupled_le`.
   - `Uniform2754CallsPrice.tape_law` (`src/Uniform2754CallsPrice.lean:18`) + `Uniform2754CallsOffers.prefix_work` ALREADY prove uniform `Tape Node Ans w` marginal (`b = 1`) and `work ≤ needed` for Owner once `Q_rem → Ans` is extended by an independent `aux : Cell → Ans` (`Fair fullDraw`) or two-step ordinal exchange!
4. **Estimates**:
   - Binary byte delta: `0` bytes (`[0, 0]`, `measured`).
   - New Lean glue on top of `4c3706104e`: `3` modules, `340–490` LoC (`estimated`), `65–120 s` VM build (`estimated`).

## Prior Completed Deliverables in Session
- **Census `9.3` (`ReachedPaidCells` + §8 `offerCarry` over `EligiblePaid`), `9.4.2` (`resultAcross`), & `7.8.5.5.1` (`Carbon3HTRootHeadroom785.md`, adopted in `4ef7cfb19e`)**: `bramcohen/carbon-3-reached-paid-cells` @ `a3b8ea00371815cb982a5f9610fc129ebe10b669`.
- **Census `7.7.3.3.2.2` (`OwnerWalkLive` + pinned `Φ_ord`)**: `bramcohen/carbon-3-owner-walk-live` @ `705ff9f5073827ff907e288adc44304d3f17fa30` (compiled @ `669911cfd7`).
