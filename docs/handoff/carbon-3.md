# Carbon-3 Live Handoff — Item (4) `orderedCache` Overlay Falsifier Complete

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-r14-ordered-cache-falsifier` (based on `origin/main` @ `a9f6e4bfc0`)
- **Queue Status**:
  1. **(1) `NonceDirectLaw2752` (`bb4599d010`)**: **DONE** (`bramcohen/carbon-3-nonce-direct-law-audit` @ `4b6f895be66c6909949f9fa73296f6ab4a755920`, `6/6` claims `SOUND`).
  2. **(2) `NonceSlotMarginal2752` (`6bc9c501c2`)**: **DONE** (`bramcohen/carbon-3-nonce-slot-marginal-audit` @ `eba7f7a82fe2da502f066255d1f8f90d247709fb`, `5/5` claims `SOUND`).
  3. **(3) `NonceGenuineSwap2752` (`91d0278ec1`)**: **DONE** (`bramcohen/carbon-3-nonce-genuine-swap-audit` @ `a7b39064d16577a31e17af1a4ef1322b8a43e876`, `6/6` claims `SOUND`).
  4. **(4) `R.14.1` Layer 6 whole-cache `readOne`/`readPair` overlay falsifier**: **DONE** (`docs/reduction/Carbon3OrderedCacheOverlay2752.md` + `docs/reduction/scripts/Carbon3OrderedCacheOverlay2752.py` + `docs/reduction/replay.toml`, complementing `g6r7` `ReaderPaintedCache2752.md` @ `27e5230d2b`).
  5. **(5) `CERT.3.2.6.2-4` hard-cap numerical recheck of `SignLogHTStageAudit2752.md` (`20477af621`)**: **NEXT** (`in_progress` immediately after reporting (4); sending `QUEUE LOW` with 1 item remaining).
