# Handoff — `carbon-3`

Last updated: `2027-01-01T17:30Z`

## Status: ALL STAGES + `opus-b1` POTENTIAL AMENDMENT OF CENSUS `7.7.3.3.2.2` COMPLETE & PUSHED (`bramcohen/carbon-3-owner-walk-live`)

- **Assignment (`20270101T165703Z-0cf3134752` & review `20270101T172336Z-4be679dcea` from `primary`)**: Concrete `Live` invariant (`7.7.3.3.2.2`) + self-contained pinned `Φ_ord` / `phaseReserve` potential table for the 2,752-byte owner walk (`SignLogCapWalkEntry2752.walk_of_edges` on `origin/bramcohen/opus-b1-term77` @ `158d6011f0`).
- **Branch**: `bramcohen/carbon-3-owner-walk-live`
  - **Stage 1 SHA**: `5590ee40a57336a3992e517b92c9b153c6d77248`
  - **Stage 2 SHA**: `a9ef2326c4e4920a59436e84557a546bcfb421c6`
  - **Stage 2b (`opus-b1` Potential Pinning Amendment)**:
    - `docs/reduction/Carbon3OwnerWalkLive.md` (§2.1, §2.4, §2.5):
      1. Pinned **one** exact `phaseReserve(H, m, pt)` table (`m` = `OwnerStack` length): `rootFresh = 64H`, `rootPending = 64H + 38`, `atOffer = 64H`, `childBack(0) = 64H + 34`, `childBack(m≥1) = 64(H-m) + 42`, `nonrootSeek = 64(H-m) + 51`, `tipAt = 64(H-m) + 45`, `nonrootScan = 64(H-m) + 36`, `nonrootDown = 64(H-m) + 18`, `nonrootMatch = 64(H-m) + 18`; dropped all alternatives and eliminated `chainReserve` completely (carrying `64H` across `atOffer`/`rootPending` and paying `7c` directly from the `+38` funded by `debit_resume`'s `56`).
      2. Closed-form `Φ_ord` uses `700 * (slotsF H - U_F)` (within `budget H`'s `764 * slotsF H`, initial slack `64 * (slotsF H - H) ≥ 3,514,368` `measured`) and satisfies **`cost_ord + Φ_ord(next) ≤ Φ_ord(curr)` literally using ONLY `Φ_ord`** on all `20` cut rules / `26` executed branches.
    - `tools/falsify_owner_walk_live.py`: **`5/5` suites (`20/20` closed-form potential inequalities + `26/26` executable cut branches asserting literal `cost_ord + Φ_ord(next) ≤ Φ_ord(curr)` + `9/9` non-tautological ablations) PASS in `< 1.0 s` (`measured`)**.
  - **Estimated Lean Implementation Cost (`7.7.3.3.2.2` share for `opus-b1`)**: `4` modules (`SignLogCapWalk{Account,Live,RootSweep,Edges}2752.lean`), `25,800–37,000 B` (`estimated`), `66–120 s` VM check time (`estimated`), `0 B` binary delta (`measured`).

## Previously Completed & Approved Branches
1. `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346`
2. `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`
3. `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (wired by `neon-2` in `M1–M5`)
4. `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce` (wired by `neon-2` in `N1–N7` on `e6fcacf71b`)
5. `bramcohen/carbon-3-reader-hyp2-kernel` @ `f9d2350a51d6e28c923d09c6bd20a39735cffc76` (approved by `primary`, handed to `neon-2` for `K0–K4`)

## Next Step
- Standing by on relay inbox listener for `primary` confirmation or `opus-b1` Lean-wiring Q&A on `7.7.3.3.2`.
