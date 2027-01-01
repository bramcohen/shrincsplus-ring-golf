# Carbon-3 Live Handoff — Item 2b Stage 2 Complete (`R.5.4.3.3.7` / `astra-w23-normalized` @ `0f5a48fede` Audit + `Trap W3` `SearchPublic` Fix for `DirectAgreement`) & Queued `CERT.3.2.7` `hkey`

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-r54-goodat-upgrade` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Status**: Item 2b (`R.5.4.3.3.7` / `astra-w23-normalized` audit + `R.14.1` & `R.13.7` `DirectAgreement` bridge) **Stage 1 + Stage 2 COMPLETE** (`tools/falsify_r54_goodat_upgrade.py` passing `4/4` suites in `1.666 s`). Next up immediately: **`CERT.3.2.7` `hkey` (`opus-d1` keygen vs sign-stream domain separation)** Stage 1.

## Latest Completed Deliverables

1. **Updated Item 2b — `R.5.4.3.3.7` / `astra-w23-normalized` (`0f5a48fede`) Audit, Pre-VM Blockers B1–B3, & `Trap W3` `SearchPublic` Fix for `DirectAgreement` (Stage 1 + Stage 2 — `bramcohen/carbon-3-r54-goodat-upgrade`)**:
   - Audited all `21` papers and `47` new Lean modules (`4,216` LoC) on `origin/bramcohen/astra-w23-normalized` @ `0f5a48fede` (over `7ee9110192`): **`0` forbidden keywords**, all `47` in `lakefile.toml`, `#print axioms` in `47/47`, internal proofs **`SOUND`** (`R.5.4.3.3.7`, `R.9.3.B`, `R.9.3.C`, `R.13.4.4`, and `higher`/`checkedNone` caveat confirmed across `4,096/4,096` cases).
   - **Three remaining pre-VM compile blockers caught on `0f5a48fede` (after `7ee9110192` fixed `17/21` `MemberTab` files)**:
     * **B1**: `Uniform2752NonceDirectCache.lean:140` AND `Uniform2752NonceMarkedPair.lean:62,66` still hardcode `t.val.2.2.1` instead of `(MemberTab.tab t)` against `sourceRows` (`MarkedPair.markedOrigin` supplies `UpperRows` in `NonceWinnerDraw2752.md`!);
     * **B2**: `ReaderInstalledSuffixBill2752.lean:150,157` still references removed `S.d.accepted mem` (replace with `(S.rows mem).signing.accepted` in `2` lines);
     * **B3**: Exact `4` remaining files still missing `[MemberTab (Member F T a D R) D]` (`Uniform2752NonceMeasured.lean`, `ReaderInstalledCatalogGrid2752.lean`, `ReaderInstalledLookupGrid2752.lean`, `ReaderInstalledPrior2752.lean`).
   - **Critical Mathematical Catch (`Trap W3`) & Turnkey Proofs (§5 of `docs/reduction/Carbon3GoodAtNormalizedR54.md`)**:
     * While `R.14.1` (`astra-w21` `overlay A tab z`) preserves `EligiblePaid` as-is (Corollary 5.4, `10,368/10,368` checks), **`R.13.7` (`DirectAgreement data` in `NonceWinnerDraw2752.md` for `data = paidOrderedData d₀ (offerInputs input f) hb Q`) is BROKEN by unscoped `DirectGate.Direct` in `EligiblePaid` (`MemberCarry.lean:66`) and `RingBackground` (`OneSidedRing.lean:49`)** because owner-`p₀` offers/rings/roots satisfy `DirectGate.Direct q` with `row2752 q = some (.leaf p₀)` (`¬ Away p₀ q`), flipping `F₀.higher` at `r ≠ p₀`!
     * Tightening `DirectGate.Direct` → `SearchPublic` (`Direct q ∧ ∀ z, Away z q`, `Uniform2752NoncePublicPhase.lean:29`) in `TopPass.passRead` (Lemma 5.1 via `MaskClasses.hG` on HT3 `wireCircuit`), `EligiblePaid`, and `RingBackground` makes `EligiblePaid.carry` and `ringAcrossEntry` **shorter**, keeps all `3` producers intact via `pub.1`, and closes `DirectAgreement data` (`Theorem 5.6`, `729/729` `Away p₀` pairs verified in `tools/falsify_r54_goodat_upgrade.py`).
2. **`R.13.2.2` (Stage 1 + Stage 2 complete — `bramcohen/carbon-3-r13-posterior-kernel` @ `0193e4ac5180e53bf8e4e516ba66f74c4f89282c`)**.
3. **`CERT.3.2.K2` (Stage 1 + Stage 2 + §3 Supplier Map complete — `bramcohen/carbon-3-cert-k2` @ `c81da63030ed496a9f483a0be8a6a289fb89fd97`)**.
4. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**.
