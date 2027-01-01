import ReaderVerifierRelease2752
import ReaderPopulation2752
import Uniform2752FinalPPoint2752

/-! # One verifier witness for both release obligations (`1.1.1.13.5`, `1.1.1.13.5.1–9`)

Formalizes `docs/reduction/ReleaseChoice2752.md`:
* `release_choose`: given a local joint supplier of `Machine` and `Installed` under the six
  antecedents (`Kp`, `¬ Gen`, `¬ ∃ j < N, bad j`, `∀ i ≤ N, real ... = Run ...`, `¬ Fail`, `¬ E`),
  constructs a single pair `b = (xs, y)` satisfying both `StepsOff` (`so`) and the `event → E`
  implication (`signal`), choosing `([], 0)` off the six antecedents (`1.1.1.13.5.8`) and the
  actual witness pair on the successful branch (`1.1.1.13.5.9`).
* `release_grid_choose`: grid specialization at `P = point2752` (`1.1.1.13.5.1`) and global
  `y = 0` (`1.1.1.13.5.2`), projecting `xsA` and `yA` from one chosen pair per usable triple
  (`1.1.1.13.5.3–4`) to supply `so` and `signal` (`1.1.1.13.5.5–6`) simultaneously.
-/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf Finset
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Channel (real)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Menu.Transport.QueueSite.Layout (Deep ReaderGateP)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Service Run IGen StepsOff Tp key gridServiceP gridDestP gridIEP)
open _root_.Alias29.U2752 (size)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (event)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Local choice of one `(xs, y)` pair for both `StepsOff` and `signal` (`ReleaseChoice2752.md`,
`1.1.1.13.5`, `1.1.1.13.5.8–9`). -/
theorem release_choose {K : Type} (pg : Programs size) (sk : SecretKey)
    (h : Hash) (p : Service size (K × Coord)) (t : Raw size Bool)
    (x : K × Coord → Label) (N : Nat) (Kp Gen Fail E : Prop)
    (bad : Nat → Prop) (P : Point)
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

/-- Grid specialization of `release_choose` at `P = point2752` (`1.1.1.13.5.1`) and global `y = 0`
(`1.1.1.13.5.2`), producing `xsA` and `yA` (`1.1.1.13.5.3–4`) together with `so` and `signal`
(`1.1.1.13.5.5–6`) on `gridDestP` / `gridServiceP` / `gridIEP`. -/
theorem release_grid_choose {K V Ω₀ : Type} (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs size)
    (Δω : {ω // Us ω} → Deep size K) (dω : {ω // Us ω} → Tp N)
    (tω : {ω // Us ω} → Raw size Bool) (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateP size K V)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (supply : ∀ (ω : {ω // Us ω}) a s,
      Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
            (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
      ¬ (I ω.1 a s ∨ L ω.1 a s) →
      ¬ η ω.1 a s →
      let h := gridDestP Δω dω tω xω G ω a s
      let es := (Run (gridServiceP Δω dω ω) (tω ω) (xω ω) N).1.2
      ∃ (xs : List Answer) (y : Answer) m pk (d : Decoded h m) need log g r T,
        Machine pg (key a s) h m pk d es need log ∧
        Nonempty (Installed pg (key a s) h m d es need point2752 xs y (η ω.1 a s) g r T)) :
    ∃ (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List Answer)
      (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Answer),
      (∀ (ω : {ω // Us ω}) a s,
        StepsOff pg (key a s) (gridDestP Δω dω tω xω G ω a s)
          (gridServiceP Δω dω ω) (tω ω) (xω ω) (fun _ => 1)
          (Keep ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
          (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N)
          False (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s)
          point2752 (xsA ω a s) (yA ω a s) N) ∧
      (∀ (ω : {ω // Us ω}) a s,
        Keep ω.1 a s →
        ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
        (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
        (∀ i ≤ N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
              (gridServiceP Δω dω ω) (tω ω) i =
            Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
        event point2752 (xsA ω a s) (yA ω a s) →
        η ω.1 a s) := by
  have hchoice : ∀ (ω : {ω // Us ω}) a s,
      ∃ b : List Answer × Answer,
        StepsOff pg (key a s) (gridDestP Δω dω tω xω G ω a s)
          (gridServiceP Δω dω ω) (tω ω) (xω ω) (fun _ => 1)
          (Keep ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
          (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N)
          False (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s)
          point2752 b.1 b.2 N ∧
        (Keep ω.1 a s →
          ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
          (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
          (∀ i ≤ N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
                (gridServiceP Δω dω ω) (tω ω) i =
              Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
          event point2752 b.1 b.2 →
          η ω.1 a s) :=
    fun ω a s =>
      release_choose pg (key a s) (gridDestP Δω dω tω xω G ω a s)
        (gridServiceP Δω dω ω) (tω ω) (xω ω) N
        (Keep ω.1 a s) (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N)
        (I ω.1 a s ∨ L ω.1 a s) (η ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
        point2752 (supply ω a s)
  refine ⟨fun ω a s => (Classical.choose (hchoice ω a s)).1,
    fun ω a s => (Classical.choose (hchoice ω a s)).2,
    fun ω a s => (Classical.choose_spec (hchoice ω a s)).1,
    fun ω a s => (Classical.choose_spec (hchoice ω a s)).2⟩

#print axioms release_choose
#print axioms release_grid_choose

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
