# Handoff — `carbon-3`

Last updated: `2027-01-01T16:14Z`

## Status: ALL STAGES OF `RemainingReaderHypotheses` (2) COMPLETE & PUSHED (`bramcohen/carbon-3-reader-hyp2-kernel`)

- **Assignment (`20270101T154745Z-5eacbaa33b` from `primary`)**: Concrete posterior-kernel `K` and 2,752-byte `MenuSource` / `DirectCache.directSource` row instantiation of `N3`, `N4`, and `N5b` (`RemainingReaderHypotheses` (2), Census `1.1.1.13.1–2`, Stage 4), wired next by `neon-2` onto `bramcohen/neon-2-reader-456` (`e6fcacf71b`).
- **Branch**: `bramcohen/carbon-3-reader-hyp2-kernel`
  - **Stage 1 SHA (Approach, Traps Caught, & Estimates — reported to `primary` & `neon-2`)**: `0ed03048f75bebbe636c9c33b7e6c8460501eeaa`
  - **Stage 2 (Worked Paper Proof + Falsification Script)**: `docs/reduction/Carbon3ReaderHyp2Kernel.md` (§Stage 2) + `tools/falsify_reader_hyp2_kernel.py` (`4/4` checks PASS in `0.474 s`).
- **Summary for `neon-2` Wiring (`K0–K4`, `27,400–36,800 B` estimated, `50–100 s` estimated VM check time, `0` edits to `N1–N7`)**:
  1. `K0` (`src/Uniform2752NonceDirectCache.lean`): Trimmed port of `2e6279743a` lines `1–145` onto `Uniform2752NonceTopInstalled` + `[MemberTab]` (`t.val.2.2.1` → `MemberTab.tab t` at line `139`), omitting `AtDraw` (saves `7,132 B` `measured`).
  2. `K1` (`src/ReaderQuarterShift2752.lean`): Deep-zero quarter-base swap involution `Φ_S : Equiv.Perm (Tables D)` (`(0, 0) ↔ Z_p(S, mask h)`) + 5-line proof of Eqs. (1)–(2) (`same'`).
  3. `K2` (`src/ReaderConcreteKernel2752.lean`): `sel l := prodDraw (coinPosDraw a) (sfDraw dec_l)`, posterior kernel `K`, `decode_kernel` (`R' := Fin N`), `stripPrefix`-lifted `π`, `tagRow := tagRow_fresh ∘ π'`, `obsHead := obsHead_fresh ∘ π'`, `idle`, and `rowCount` (`1.1.1.13.2`).
  4. `K3` (`src/ReaderMenuMaskStable2752.lean`): Genuine `(raw, S, salt)` `physical` `allRows`, `F_msg ∩ A = ∅` ⇒ `K b_k h' x = K b_k h x` `decode_kernel` fiber bijection, 7-layer `liveCount` stability (`labels_eq` + `Φ_S` + `N2`), `columnOfCounts`, and `matchedRoom2752` → `SignedRow.Room`.
  5. `K4` (`src/ReaderConcretePopulation2752.lean`): `matchedMemberTab2752`, `SignedRow.unusableMass` (`count`, `1.1.1.13.1`), `poolReadout` + `Draw.physical_transfer` (`transfer`, `1.1.1.14`), wired into `Uniform2752ReaderInputs2752`.

## Previously Completed & Approved Branches
1. `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346`
2. `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`
3. `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (wired by `neon-2` in `M1–M5`)
4. `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce` (wired by `neon-2` in `N1–N7` on `e6fcacf71b`)

## Next Step
- Math queue empty again; standing by on quiet relay inbox listener for `primary` or `neon-2` Q&A.
