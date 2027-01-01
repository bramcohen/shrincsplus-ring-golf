# Source Audit of `R.9.3.C` (`Uniform2752NoncePaidInactive.paidInactiveSuccess`)

## 0. Verdict and Scope

- **Leaf**: `R.9.3.C` — `Uniform2752NoncePaidInactive.paidInactiveSuccess` (`SignedRow.paidInactiveSuccess`)
- **Reviewed revision**: `d288a6bc0586c0efe3b60fb9cb03879354ca5bbe` (`origin/bramcohen/astra-w23-normalized`), checked against `docs/lean/checklist.toml` (`5e1514e333`), upstream leaves `R.9.3.A` (`Uniform2752NonceMemberCarry`), `R.9.3.B` (`offered_to_eligiblePaid`), and `R.5.4.3.3.7` (`Uniform2752NonceNormalizedStart.deterministic_normalized_observation`), and downstream consumers `Uniform2752NonceWinnerEvidence.winnerEvidence` (`R.13.4.4`) and `Uniform2752NonceWinnerRanks.winnerRankEvidence`.
- **Source audit verdict**: **`SOUND`** at `d288a6bc0586c0efe3b60fb9cb03879354ca5bbe`. The proof is complete, non-circular, free of `sorry`/`native_decide`/`bv_decide`/custom `axiom` across its entire `8,912`-module root import closure (`0` missing root modules, Measured; `#print axioms` directives present for `offered_to_eligiblePaid`, `paidInactiveSuccessOfObservation`, and `paidInactiveSuccess`; only the 3 already-tracked `Alias29RvTactic` `implemented_by` attributes appear in the transitive closure), and its exact signature is already consumed without adaptation by `winnerEvidence` and `winnerRankEvidence`. No VM build receipt is claimed here.

---

## 1. Mathematical & Source Verification (`d288a6bc05`)

1. **Non-circular `offerInputs` construction (`lines 46–48`)**:
   - `offerCarry t p : Fin (2^64)` (`Uniform2752NonceMemberCarry.lean:77`, `R.9.3.A`) reads `(Payment.result e.choose .ht0).2.2` from any witness `x : Paid` with `x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x` (`0` otherwise), depending only on `(t.val.2.1.1, ordinaryHash t)` and **never** on `OwnerInputs` or any `Menu`.
   - `offerInputs input f` overrides `f.start` via `f.withCarry input offerCarry` (`start t p := ownerStartAt input p (offerCarry t p)`) and sets `higher t p := ∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x`. Because `offerCarry_eq` proves `(offerCarry t x.p).val = (Payment.result x .ht0).2.2` for **every** `EligiblePaid` run `x` at `(t.val.2.1.1, ordinaryHash t)` (via `EligiblePaid.carry`'s `ht2 → ht1 → ht0` cascade), all eligible paid runs at `(t, p)` share the identical `ht0` carry and pre-installation start state `ownerStartAt input p (offerCarry t p)`.
2. **`offered_to_eligiblePaid` (`lines 50–81`, `R.9.3.B`)**:
   - Given `out : Offered w.sk w.h p` (`Uniform2752NonceOffered.lean:39`) at a usable draw point `z` with member `t = indexAt rs Q sites back ⟨z.1, ok⟩` and `rs = directRows d hb`, unpacks `⟨x, v, u, sk, hash, rfl, _, ret⟩` with `ReturnedOffer x v u`.
   - Combines `attachedExpanded`, `lastKeeps`, and `installedCoeff` on `B = installedDraw rs Q sites back` with `TopReplay.trueLeaf`, `TopReplay.scheduled`, and `DirectGate.read ... (directFixed d hb Q t)` to establish `EligiblePaid t.val.2.1.1 (ordinaryHash t) x`.
3. **`paidInactiveSuccessOfObservation` & `paidInactiveSuccess` (`lines 83–108`, `R.9.3.C`)**:
   - Unfolds `PaidInactiveSuccess d (offerInputs input f) hb Q sites back inside` (`Uniform2752NonceOwnerRanks.lean:45`), where `rs = paidOrderedRows d (offerInputs input f) hb Q` is definitionally `directRows (paidOrderedData d (offerInputs input f) hb Q) hb`.
   - Applies `offered_to_eligiblePaid` at `d' := paidOrderedData d (offerInputs input f) hb Q` to obtain `⟨x, v, u, sk, hash, rfl, ret, el⟩`. (The inactive hypothesis `¬ (rs t).menu.active p` is rightly unused because `NormalizedOffer` produces the pre-installation ordered snapshot `Ordered.observed` unconditionally from `ReturnedOffer`, `LocalSeek`, `Menu.High`, and `U`.)
   - Unpacks `⟨seek, high, _⟩ := ownerStartAt_spec input x.p (offerCarry t x.p)`, rewrites `(offerCarry t x.p).val` to `(Payment.result x .ht0).2.2` via `offerCarry_eq el`, witnesses `up : (offerInputs input f).higher t x.p := ⟨x, rfl, el⟩`, applies `obs : NormalizedOffer input` (`Uniform2752NonceNormalizedOffer.lean:14`), and rewrites `x.sk = w.sk`, `x.h = w.h` (`rw [sk, hash] at hit`) to match the exact goal of `PaidInactiveSuccess`.
   - `paidInactiveSuccess` discharges `obs` via `deterministic_normalized_observation input` (`Uniform2752NonceNormalizedStart.lean:47`, `R.5.4.3.3.7`).

---

## 2. Checklist & Consumer Reconciliation

1. **Missing direct premise edge `R.9.3.B` on `R.9.3.C`**:
   - In `docs/lean/checklist.toml` (`5e1514e333`), `R.9.3.C` lists `premises = ["R.9.3.A", "R.5.4.3.3.7"]`. Line 90 of `Uniform2752NoncePaidInactive.lean` directly calls `offered_to_eligiblePaid` (`R.9.3.B`, defined at line 50 of the same file), so `R.9.3.B` should be added to `R.9.3.C`'s `premises` (and `R.9.3.B`'s recorded `sha = "151bd55282"` reconciled with `d288a6bc05` on the integrated `astra-w23-normalized` / `bundle-0101e` line).
2. **Downstream consumer & `paidBase` alignment**:
   - Both `Uniform2752NonceWinnerEvidence.winnerEvidence` (`d288a6bc05`, line 58, `R.13.4.4`) and `Uniform2752NonceWinnerRanks.winnerRankEvidence` (`d288a6bc05`, line 63) call `paidInactiveSuccess input (winnerData input d f hb Q) f hb Q sites back inside` directly with zero remaining adapters.
   - The leading parameter `(input : ShrincsGolf.Input legacy2752.sizes .sign)` matches `NoncePaidBaseChecklist2752.md` (`17b738a508`), which scopes `input` before `sel` in `ConcretePopulationSpec` so the same `input` supplies both `PaidCylinder.paidBase hb input` and `offerInputs input f`.

Certified value, source-byte, and checking-time deltas: `0` (source audit only).
