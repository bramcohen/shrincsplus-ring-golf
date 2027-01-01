import ReaderInstalledEvidence2752
import ReaderVerifierRelease2752

/-! # Panel issue advance, digest presence, and verifier release choice
(`5.3.2.3.1–2`, `5.7`, `5.8.7`, `5.9.1.4`)

Formalizes `docs/reduction/NoncePanelPrior2752.md` §3, `docs/reduction/NoncePresent2752.md` §§2–3,
and `docs/reduction/ReleaseChoice2752.md`:
* **§1 (`5.3.2.3.1–2`)**: `point2752_h` (`point2752.h = 197`) and `point2752_T`
  (`point2752.T = 75723`) — 0 premises.
* **§2 (`5.7` local step)**: `Signing.Match.issue_advance` — local writer advance when
  `r.selector = none` (`NoncePanelPrior2752.md` §3); `supply` (opening + packed row at
  `issuedKey`) is owned by `5.7` / `ReaderLookupSupport2752` §§8–11 + `ReaderMaskPlan` §§3–4.
* **§3 (`5.8` present reduction, `5.9.1.4`)**: `Signing.digest_eq_some` and
  `Signing.digestAccepted_eq_some` (`hpick` owned by `5.8.4` / `ReaderUpperRecovery`, `hheld`
  owned by `5.8.3` / `NonceIssue`, `hacc` owned by `ReaderMaskPlan`), plus `liveLinkExt`,
  `liveLinkExt_off`, `liveLinkExt_iff` (0 extra premises).
* **§4 (`5.8.7`, `5.8.7.1–3`)**: `release_choose_587` — chooses one `(xs, y)` pair per usable
  triple to discharge both `StepsOff` (`so`) and `signal` via `VerifierRelease.release_pair`;
  `supply` (joint `Machine` + `Installed` witness) is owned by `5.8.1–4` / `1.1.1.13.5.7`.

Not proved in this file: full `5.3` (`RunGrid` without `Recorded`), `5.7.2`
(`eligibleResult`/`eligibleRing`), `5.7.4` (two-trial byte equality), and `5.8.1–4`
(`Machine` + `Installed` construction), which remain separate obligations.
-/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Channel (real)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Menu.Transport.QueueSite.Layout (Deep ReaderGateP)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Service Run IsSign StepsOff)
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg opening)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (event)
open _root_.Alias29.Contest (SaltWire)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Uniform2752.Digest (pick)
open Uniform2752.Digest.Payment (held)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
  (Machine Installed release_pair)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

/-! ## 1. `point2752` parameters (`5.3.2.3.1–2`) -/

theorem point2752_h : point2752.h = 197 := rfl

theorem point2752_T : point2752.T = 75723 := rfl

/-! ## 2. Exact local replacement for `advance` at `r.selector = none` (`5.7`, `5.3.2`) -/

namespace Signing
variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
  {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
  {r : Signing} {d : Menu V} {h : Hash}

/-- Local writer advance when `r.selector = none` (`NoncePanelPrior2752.md`, `5.7`, `5.3.2`). -/
theorem Match.issue_advance
    (x : r.Match d h w B ω i j S) (off : r.selector = none)
    {n : ℕ} (ag : w.Agree n) (act : w.Active n)
    (sign : IsSign w.p w.tree w.x n)
    (supply : ∀ m k es rel,
      Run w.p w.tree w.x n = ((Raw.sign m k, es), rel) →
      ∀ z, evalWithAnswerFn w.h (CappedWriter.programs .sign (w.sk, m)) = some z →
        w.kept (w.place m z) →
        opening (config r.game) (starts r.salt) (r.digest d h) m =
          some (issuedKey w m z) ∧
        (r.rows (issuedKey w m z)).bind
          (fun row => row.pack (issuedKey w m z)) = some z) :
    w.Agree (n + 1) := by
  obtain ⟨m, k, es, rel, node⟩ := sign
  obtain ⟨z, out, kept⟩ := act m k es rel node
  obtain ⟨op, packed⟩ := supply m k es rel node z out kept
  apply trialNext w ag
  rw [node]
  apply (LogStep.sign_step CappedWriter.programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  refine Eq.trans ?_ out.symm
  rw [x.grid.service, gridServiceP, ← B.hd ω i j, x.row.layer]
  change r.reply d h m = some z
  rw [reply, off]
  unfold issue
  rw [op]
  exact packed

/-! ## 3. Digest presence on one witness (`5.8`, `NoncePresent2752.md` §2) -/

/-- Presence of `r.digest d h (z, m)` from `pick` and `held d.active` (`NoncePresent2752.md`). -/
theorem digest_eq_some (r : Signing) (d : Menu V) (h : Hash)
    (z : SaltWire.Salt) (m : Message) (p : P)
    (hpick : pick (mark r.pair) (h (msg z m)) = some p)
    (hheld : held d.active p) :
    r.digest d h (z, m) = some (h (msg z m)).toFin := by
  unfold digest
  rw [hpick]
  simp only [Option.bind_some, if_pos hheld]

/-- Presence of `r.digestAccepted d h (z, m)` from `pick`, `held d.active`, and `r.accepted`. -/
theorem digestAccepted_eq_some (r : Signing) (d : Menu V) (h : Hash)
    (z : SaltWire.Salt) (m : Message) (p : P)
    (hpick : pick (mark r.pair) (h (msg z m)) = some p)
    (hheld : held d.active p) (hacc : r.accepted p) :
    r.digestAccepted d h (z, m) = some (h (msg z m)).toFin := by
  unfold digestAccepted
  rw [hpick]
  simp only [Option.bind_some, if_pos ⟨hheld, hacc⟩]

end Signing

/-! ## 4. Live-link extension off usability (`NoncePresent2752.md` §3, `5.9.1.4`) -/

/-- Extend a live-subtype link predicate by `False` off usability (`NoncePresent2752.md`). -/
def liveLinkExt {Ω : Type} (Us : Ω → Prop)
    (liveLink : {ω // Us ω} → Half → Half → Prop) (ω : Ω) (a s : Half) : Prop :=
  ∃ u : Us ω, liveLink ⟨ω, u⟩ a s

theorem liveLinkExt_off {Ω : Type} (Us : Ω → Prop)
    (liveLink : {ω // Us ω} → Half → Half → Prop) {ω : Ω} (a s : Half) (hnu : ¬ Us ω) :
    ¬ liveLinkExt Us liveLink ω a s :=
  fun ⟨u, _⟩ => hnu u

theorem liveLinkExt_iff {Ω : Type} (Us : Ω → Prop)
    (liveLink : {ω // Us ω} → Half → Half → Prop) (ω : {ω // Us ω}) (a s : Half) :
    liveLinkExt Us liveLink ω.1 a s ↔ liveLink ω a s :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨ω.2, h⟩⟩

/-! ## 5. Single `(xs, y)` choice for `StepsOff` and `signal` (`5.8.7`, `5.8.7.1–3`) -/

/-- Single choice of `(xs, y)` per usable triple for `5.8.7` (`ReleaseChoice2752.md`). -/
theorem release_choose_587 {K : Type} (pg : Programs _root_.Alias29.U2752.size) (sk : SecretKey)
    (h : Hash) (p : Service _root_.Alias29.U2752.size (K × Coord))
    (t : Raw _root_.Alias29.U2752.size Bool) (x : K × Coord → Label)
    (N : Nat) (Kp Gen Fail E : Prop) (bad : Nat → Prop) (P : Point)
    (supply : Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) → ¬ Fail → ¬ E →
      let es := (Run p t x N).1.2
      ∃ (xs : List Answer) (y : Answer) m pk (d : Decoded h m) need log g r T,
        Machine pg sk h m pk d es need log ∧
        Nonempty (Installed pg sk h m d es need P xs y E g r T)) :
    ∃ b : List Answer × Answer,
      StepsOff pg sk h p t x (fun _ => 1) Kp bad Gen False Fail False E
        P b.1 b.2 N ∧
      (Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
        (∀ i ≤ N, real pg sk h p t i = Run p t x i) →
        event P b.1 b.2 → E) := by
  by_cases hC : Kp ∧ ¬ Gen ∧ (¬ ∃ j < N, bad j) ∧
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) ∧ ¬ Fail ∧ ¬ E
  · obtain ⟨hkp, hng, hnb, hag, hnf, hne⟩ := hC
    obtain ⟨xs, y, m, pk, d, need, log, g, r, T, hm, ⟨hi⟩⟩ := supply hkp hng hnb hag hnf hne
    refine ⟨(xs, y), release_pair pg sk h p t x N Kp Gen Fail E bad P xs y
      (fun hf => absurd hf hnf) (fun _ _ _ _ _ _ => ⟨m, pk, d, need, log, g, r, T, hm, ⟨hi⟩⟩)⟩
  · refine ⟨([], 0), release_pair pg sk h p t x N Kp Gen Fail E bad P [] 0
      (fun _ => rfl) (fun hkp hng hnb hag hnf hne =>
        False.elim (hC ⟨hkp, hng, hnb, hag, hnf, hne⟩))⟩

#print axioms point2752_h
#print axioms point2752_T
#print axioms Signing.Match.issue_advance
#print axioms Signing.digest_eq_some
#print axioms Signing.digestAccepted_eq_some
#print axioms liveLinkExt_off
#print axioms liveLinkExt_iff
#print axioms release_choose_587

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
