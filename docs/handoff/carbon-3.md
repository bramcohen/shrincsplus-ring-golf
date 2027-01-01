# Carbon-3 Live Handoff — Stage-Coupling Premises `hcouple` (`CERT.3.2.6.1–4`)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-stage-coupling` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Deliverables**:
  - `docs/reduction/Carbon3StageCoupling.md` (**Stage 1 + Stage 2 complete**: audit verdict against `4c3706104e`, keygen-conditioned coordinate-cylinder interface `StageTraceCyl`, and complete Lean-ready worked proofs for all 4 `hcouple` premises `CERT.3.2.6.1–4`)
  - `tools/falsify_stage_coupling.py` (**`6/6` suites passing in `0.431 s`**, `measured`)
- **Status**: **Stage 2 complete and pushed; ready for `neon-1` / `opus-d1` Lean wiring**. Next queued task: short Stage-1 audit of **`CERT.3.2.K2`** (`20270101T193244Z-c3f35124c6`).

## Exact Lean Wiring Summary for `neon-1` and `opus-d1` (`CERT.3.2.6.1–4`)

1. **Zero Edits Needed to `SignLogCapMomentStages2752.lean` RHS Expressions**:
   - **Owner (`s = 0`, `hstage0_of_coupling`)**: witness `N := Alias29.Shortage.Node`, `V := Alias29.Shortage.Ans`, `π := Alias29.Shortage.merkleNodeOf`, `res := Alias29.Shortage.rsd` (`hbal` by `Alias29.Shortage.bal_rsd`), `acc := Uniform2752.CountScreen.Draw.accept 0 c₀ (fun d => decide ((Draw.layer 0).Screened d))` with **`c₀ := 0` fallback on empty fibers** (`hx` by `Uniform2752.CountScreen.Draw.screened_card`, `KH = 128070`, `NSs = 3199870010607987969621066592200204`), `b = 1`.
   - **HT0 / HT1 / HT2 (`s = 1, 2, 3`, `hstage1..3_of_coupling`)**: witness `b := htResidueDensity` (`0 ≤ b ≤ htResidueDensity` by `zero_le_one.trans one_le_htResidueDensity` and `le_rfl`). At `s = 3`, `E₃` allows any `a = g q₀` with `PhysSelect.kind mark₀ fs a = .fresh w`; decompose $E_3 = \bigsqcup_{a \in A_{\text{fresh}}(w)} (E_3 \wedge g(q_0) = a)$ into single-place coordinate cylinders and sum back (since $B_{\text{HT2}}$ is independent of $a$).
2. **Four Non-Negotiable Concrete-Trace / Definition Guards (All Verified & Ablation-Tested in `tools/falsify_stage_coupling.py`)**:
   - **Keygen `(tree₀, mark₀)` cylinder (`StageTraceCyl` in §2.1.2)**: Condition on an outer keygen/witness cylinder `Cyl S_key v_key` fixing `(tree₀, mark₀)` and `SaltWire.seed entry` with `∀ q ∈ S_key, TargetStages.common q` (works identically whether conjoined into `E_s'` at constant `(fun _ => tree₀, fun _ => mark₀)` or folded into an extended transcript `(c_key, c)`).
   - **Post-setup sub-cylinder split (Theorem 2.3)**: Partition each stage cylinder by `transcriptBefore ... (tEntry g) g` (`≤ setup_s` blocks) before invoking `ordinalCoupleEquiv` — this fixes Owner row-2 `Bases` with **zero** requirement that fixed WOTS/ring-row-`2..45` setup queries be unread before stage $s$.
   - **Two-step Owner coupling via `Fair.fill` (Lemma 2.9)**: Couple physical `Unread S_pre → Ans` via `ordinalCoupleEquiv` to old-profile ordinal `Ans` arrays first, then embed bottom-up into `Uniform2754.Calls.Tape Node Ans w` via `Uniform2754.Calls.Fair.fill` (`Uniform2754CallsFill.lean`). This avoids the `x, y < 2^128` vs `Node = BitVec 129` (`2^129`) domain restriction of `Uniform2752MaskClasses.{join_match, offer_match}` while preserving the exact uniform marginal (`b = 1`).
   - **Mandatory `offerHitWithin O_s ∧ noRefusal14BeforeHit` inside `Good_s` (Suite `F6`)**: Because `N_0 = 1,150,000 > O_0 = 722,181` and `N_1 = 1,100,000 > O_1 = 898,520`, `Good0` and `Good1` **must** require a screened hit within the first $O_s$ offers before the 14th refusal (`stageBadQ 0..3` already pay `(1 - x_s)^{O_s} + q_s^{14}` alongside `L_s + δ_s`).
3. **Cost Summary**:
   - Signer / Verifier RISC-V binary byte delta: `0` bytes (`[0, 0]`, `measured`).
   - Proposed Lean glue on top of `4c3706104e`: `3` modules (`SignLogCapMoment{Cylinder,HTCouple,OwnerCouple}2752.lean`), `340–490` LoC (`estimated`), `65–120 s` VM build (`estimated`).

## Prior Completed Deliverables in Session
- **Census `9.3` (`ReachedPaidCells` + §8 `offerCarry` over `EligiblePaid`), `9.4.2` (`resultAcross`), & `7.8.5.5.1` (`Carbon3HTRootHeadroom785.md`, adopted in `4ef7cfb19e`)**: `bramcohen/carbon-3-reached-paid-cells` @ `a3b8ea00371815cb982a5f9610fc129ebe10b669`.
- **Census `7.7.3.3.2.2` (`OwnerWalkLive` + pinned `Φ_ord`)**: `bramcohen/carbon-3-owner-walk-live` @ `705ff9f5073827ff907e288adc44304d3f17fa30` (compiled @ `669911cfd7`).
