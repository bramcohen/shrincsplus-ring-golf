# Handoff — `carbon-3`

Last updated: `2027-01-01T17:26Z`

## Status: ALL STAGES OF CENSUS `7.7.3.3.2.2` (OWNER WALK `Live` INVARIANT) COMPLETE & PUSHED (`bramcohen/carbon-3-owner-walk-live`)

- **Assignment (`20270101T165703Z-0cf3134752` from `primary`)**: Concrete `Live` invariant (`7.7.3.3.2.2`) for the 2,752-byte owner walk (`SignLogCapWalkEntry2752.walk_of_edges` on `origin/bramcohen/opus-b1-term77` @ `158d6011f0`), pairing with `opus-b1`'s potential (`7.7.3.3.2.1`) so `opus-b1` can write the Lean closure of `7.7.3.3.2`.
- **Branch**: `bramcohen/carbon-3-owner-walk-live`
  - **Stage 1 SHA (Approach, 5 Baseline Traps Caught, Exact Lean `Live` Definition, & Estimates — reported to `primary`, `neon-2`, `opus-b1`)**: `5590ee40a57336a3992e517b92c9b153c6d77248`
  - **Stage 2 (Worked Cut-by-Cut Paper Proof + Falsification Script)**:
    - `docs/reduction/Carbon3OwnerWalkLive.md` (§Stage 1 + §Stage 2):
      1. Exact Lean `WalkCtx`, `OwnerAccount`, `OwnerControl`, `OwnerLengths`, `OwnerIdle`, `OwnerScanning`, `OwnerRest`, `OwnerStack`, 9-constructor single-ticket `OwnerPoint`, `TreeRegs` vs `OfferRegs`, `RetainedState`, `PhysicalState`, `StateInv`, and decoupled `BudgetOK` interface.
      2. Worked proofs of `Start` initiality (`Source` + `Start` → `rootFresh 0` at `budget H`), 5 reusable memory-frame transport lemmas + `.1` (`Steps SignerLog.image`) extraction shortcut for `opus-b1`, and preservation / clean exit (`Edge`) across all 10 required cuts (`full`, `tip`, `partner hit`, `exhaustion`, `deep save`, both `indexed` outcomes, `root cursor`, all 4 `callback` judge outcomes, and `miss`).
    - `tools/falsify_owner_walk_live.py`: **`5/5` suites (`26/26` cut branches + `8/8` non-tautological ablations + `55`-module live Lean audit + `8,006`-word RV64 binary decode) PASS in `0.730 s` (`measured`)**.
  - **Estimated Lean Implementation Cost (`7.7.3.3.2.2` share for `opus-b1`)**: `4` modules (`SignLogCapWalk{Account,Live,RootSweep,Edges}2752.lean`), `25,800–37,000 B` (`estimated`), `66–120 s` VM check time (`estimated`), `0 B` binary delta (`measured`).

## Previously Completed & Approved Branches
1. `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346`
2. `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`
3. `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (wired by `neon-2` in `M1–M5`)
4. `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce` (wired by `neon-2` in `N1–N7` on `e6fcacf71b`)
5. `bramcohen/carbon-3-reader-hyp2-kernel` @ `f9d2350a51d6e28c923d09c6bd20a39735cffc76` (approved by `primary`, handed to `neon-2` for `K0–K4`)

## Next Step
- Standing by on relay inbox listener for `primary` review or `opus-b1` Lean-wiring Q&A on `7.7.3.3.2`.
