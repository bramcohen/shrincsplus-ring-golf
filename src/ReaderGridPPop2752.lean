import ReaderPathPop2752
import ReaderGridP2752
import ReaderGateDisj2752

/-! Population-summed placement-grid path estimate (`ReaderPopulation2752.md`).

* `installedPath2752_place_pop`: `installedPath2752_place` (gates of type `ReaderGateP`, using
  `coupled_gridP`) factored through `installedPath2752_pop`, taking population-summed `hI_pop` and
  `hL_pop` alongside per-exterior `hKb`.
* `installedPath2752_place_of_pop`: the pointwise `installedPath2752_place` interface as a
  corollary by summing `hIb` and `hLb` over `ω`.
* `installedPath2752_gridData_pop`: `installedPath2752_place_pop` specialized to `GridData.gate`
  of `ReaderGateDisj2752`, discharging `hΔ` and `hk` by `gate_Δ` and `gate_sk`.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf Finset
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel
open _root_.Alias29.TableRun
open _root_.Alias29.Contest
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550

variable {sz : Sizes} {K : Type}

set_option exponentiation.threshold 1600 in
/-- **R10 in placement form (population residual).** `installedPath2752_place` consuming
population-summed `hI_pop` and `hL_pop` alongside per-exterior `hKb`. -/
theorem installedPath2752_place_pop {V : Type} {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp N) (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) (xω ω)
          (Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < N, IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) N (gridIEP Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
      (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P (xsA ω a s) (yA ω a s) N)
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤ D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤ M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridServiceP Δω dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  refine installedPath2752_pop Us N pg X x1 (gridDestP Δω dω tω xω G) (gridServiceP Δω dω) tω xω
    Keep I L η (gridIEP Δω dω tω xω G) P y D0 M A H0 Z Hu T Kc star Jx ε hX
    (coupled_gridP Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0 eD eM eA budget hε hI_pop hKb
    hL_pop
  · intro ω a s
    exact signSplitKG_mono _ _ _ _ _ _ _ _ _ N (hIL ω a s)
      (signSplitKG_launch pg (key a s) _ _ (tω ω) (xω ω) N _ _ (Active ω a s) (Fits ω a s)
        (lastWriter ω a s) (fits ω a s))
  · intro ω a s
    exact descentK_reader pg (key a s) _ _ (tω ω) (xω ω) N _ _ _ _ _ P (xsA ω a s) (yA ω a s) y
      (so ω a s) (signal ω a s)
  · intro ω a s
    have c := cnt_four (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U (G ω a s).R (G ω a s).Q
      (G ω a s).zavail (G ω a s).M (G ω a s).hid (G ω a s).vs (G ω a s).fi (G ω a s).vo
      (G ω a s).un (G ω a s).pl N
    have := hD0 ω a s
    have := hM ω a s
    have := hA ω a s
    unfold gridIEP
    linarith

set_option exponentiation.threshold 1600 in
/-- The pointwise `installedPath2752_place` interface as a corollary of `installedPath2752_place_pop`. -/
theorem installedPath2752_place_of_pop {V : Type} {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp N) (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) (xω ω)
          (Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < N, IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) N (gridIEP Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
      (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P (xsA ω a s) (yA ω a s) N)
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤ D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤ M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridServiceP Δω dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤
      ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  have c128 : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
  have hIp := hI_pop_of_blocks (2^128) I Kc hIb
  have hLp := hL_pop_of_blocks (2^128) N L hLb
  rw [c128] at hIp hLp
  exact installedPath2752_place_pop Us N pg X x1 Δω dω tω xω G hΔ hk Keep I L η P y Active Fits
    xsA yA D0 M A H0 Z Hu T Kc star Jx ε hX lastWriter fits hIL so signal hD0 hM hA hJ
    d0 m0 a0 z0 j0 eD eM eA budget hε hIp hKb hLp

set_option exponentiation.threshold 1600 in
/-- `installedPath2752_place_pop` specialized to `GridData.gate` (`ReaderGateDisj2752`),
discharging `hΔ` and `hk` automatically via `gate_Δ` and `gate_sk`. -/
theorem installedPath2752_gridData_pop {V : Type} {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (D : GridData sz K V {ω // Us ω})
    (Tf : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Query → BitVec 256)
    (dω : {ω // Us ω} → Tp N) (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP D.Δ dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP D.Δ dω tω xω (D.gate Tf) ω a s j) →
      ∀ i < N, real pg (key a s) (gridDestP D.Δ dω tω xω (D.gate Tf) ω a s)
            (gridServiceP D.Δ dω ω) (tω ω) i =
          Run (gridServiceP D.Δ dω ω) (tω ω) (xω ω) i →
        IsSign (gridServiceP D.Δ dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDestP D.Δ dω tω xω (D.gate Tf) ω a s)
          (gridServiceP D.Δ dω ω) (tω ω) (xω ω)
          (Run (gridServiceP D.Δ dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP D.Δ dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP D.Δ dω tω xω (D.gate Tf) ω a s j) →
      ∀ i < N, IsSign (gridServiceP D.Δ dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s)
      (gridDestP D.Δ dω tω xω (D.gate Tf) ω a s)
      (gridServiceP D.Δ dω ω) (tω ω) (xω ω) N (gridIEP D.Δ dω tω xω (D.gate Tf) ω a s)
      (Active ω a s) (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s)
      (gridDestP D.Δ dω tω xω (D.gate Tf) ω a s)
      (gridServiceP D.Δ dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s)
      (gridIEP D.Δ dω tω xω (D.gate Tf) ω a s)
      (IGen (key a s) (gridServiceP D.Δ dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P (xsA ω a s) (yA ω a s) N)
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP D.Δ dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIEP D.Δ dω tω xω (D.gate Tf) ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDestP D.Δ dω tω xω (D.gate Tf) ω a s)
            (gridServiceP D.Δ dω ω) (tω ω) i =
          Run (gridServiceP D.Δ dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitDQ (D.Δ ω) (xω ω) (tω ω) (dω ω) (D.Q ω) (D.zavail ω) i) ≤ D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitMid (D.Δ ω) (xω ω) (tω ω) (dω ω) (D.M ω) (D.hid ω) i) ≤ M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitUp (D.Δ ω) (xω ω) (tω ω) (dω ω) (D.U ω) i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridServiceP D.Δ dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) :=
  installedPath2752_place_pop Us N pg X x1 D.Δ dω tω xω (D.gate Tf) (gate_Δ D Tf) (gate_sk D Tf)
    Keep I L η P y Active Fits xsA yA D0 M A H0 Z Hu T Kc star Jx ε hX lastWriter fits hIL so
    signal hD0 hM hA hJ d0 m0 a0 z0 j0 eD eM eA budget hε hI_pop hKb hL_pop

#print axioms installedPath2752_place_pop
#print axioms installedPath2752_place_of_pop
#print axioms installedPath2752_gridData_pop
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
