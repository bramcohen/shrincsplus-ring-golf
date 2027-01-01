# Handoff — `carbon-3`

Last updated: `2027-01-01T17:16Z`

## Status: CENSUS `7.7.3.3.2.2` (OWNER WALK `Live` INVARIANT) — STAGE 1 PUSHED, STAGE 2 IN PROGRESS (`bramcohen/carbon-3-owner-walk-live`)

- **Assignment (`20270101T165703Z-0cf3134752` from `primary`)**: Concrete `Live` invariant (`7.7.3.3.2.2`) for the owner walk (`SignLogCapWalkEntry2752.walk_of_edges` on `origin/bramcohen/opus-b1-term77` @ `158d6011f0`), pairing with `opus-b1`'s potential (`7.7.3.3.2.1`) so `opus-b1` can write the Lean closure of `7.7.3.3.2`.
- **Branch**: `bramcohen/carbon-3-owner-walk-live`
  - **Stage 1 (Approach, 5 Baseline Traps Caught, Exact Lean `Live` Definition, Cut-to-Theorem Map, & Cost Estimates)**: `docs/reduction/Carbon3OwnerWalkLive.md` (§Stage 1).
  - **Key Stage 1 Findings**:
    1. Clean decoupling `LiveAt ctx a u := ∃ acc pt, StateInv ctx acc pt u ∧ BudgetOK (height p) acc pt u a`, where `OwnerAccount = (c, swept)` (`idx = c 2 + c 3` on every live state because rejected indexed attempts exit immediately to `Returned.inr` in the same `.pair` `Edge.step`), `OwnerPoint` has 9 single-ticket cut constructors (`rootFresh`, `rootPending`, `nonrootSeek`, `tipAt`, `nonrootDown`, `nonrootScan`, `nonrootMatch`, `childBack`, `atOffer`), and `StateInv` bundles `PhysicalState` (`Store`, both `Fin 128` `Heads` banks with `≤ 256` per chain, `CacheOK`, `Frozen`, `rootLeft`), `RetainedState` (`Retry`, `0x100000 = l.link`, `PathWire.Header`, `4368`, `0x1908`, `OfferZero.Table`, `4320`, `pad < 14`, `count ≤ 1150000`), and mode-aware `TreeRegs` vs `OfferRegs`.
    2. Five critical baseline traps caught upfront: (i) omit `x26 = 0` (`twins = 0`) from `StateInv` because physical twin collisions set `x26 = 1` and `paid_edge` handles `Veto` via `Exit.veto`; (ii) root-child `Heads` has `128` buckets (`Fin 128`) × `≤ 256` links; (iii) `probesT H` sums `twins (c r)` over `4 ≤ r < 2 * d.count` while `testsQ H` sums `swept r` over `2 ≤ r < d.count`; (iv) fold `miss` directly into `full` and `¬ Accept` indexed-miss edges so `ChildReady` is never needed post-clobber; (v) allow `off ≤ width step` (inclusive) in `OwnerScanning` for last-element partner hits.
    3. Lean cost estimate for `7.7.3.3.2.2`: `4` modules, `25,800–37,000 B` (`estimated`), `66–120 s` VM check time (`estimated`), `0 B` binary delta (`measured`).
  - **Stage 2 (In Progress Right Now)**: Complete worked cut-by-cut paper proof of `Start` entry + preservation/exit at every cut + `tools/falsify_owner_walk_live.py` exercising every cut and live-auditing all `SignLogCapWalk*2752` theorem premises against `StateInv`.

## Previously Completed & Approved Branches
1. `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346`
2. `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`
3. `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (wired by `neon-2` in `M1–M5`)
4. `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce` (wired by `neon-2` in `N1–N7` on `e6fcacf71b`)
5. `bramcohen/carbon-3-reader-hyp2-kernel` @ `f9d2350a51d6e28c923d09c6bd20a39735cffc76` (approved by `primary`, handed to `neon-2` for `K0–K4`)
