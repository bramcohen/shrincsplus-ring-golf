import ReaderGrid2752
import ReaderGridP2752
import Uniform2752ReaderPopulationPath

/-! Supply both gate interfaces of R10 using residual estimates summed
over the population. The exterior remains fixed only for the seed grid.
See ReaderPopulationGates2752.md. -/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1600
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)

variable {sz : Sizes} {K : Type}

theorem installedPath2752_gates_pop {V : Type} {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp N) (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    -- the sign branch (R9)
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N, real pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) (xω ω)
          (Run (gridService Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N, IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) N (gridIE Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    -- the verification branch (R9)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE Δω dω tω xω G ω a s)
      (IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P (xsA ω a s) (yA ω a s) N)
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    -- the paid hits (cnt)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤ D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤ M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridService Δω dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hI : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hK : 119808 * (∑ ω, ∑ a, ∑ s, Kc ω a s) ≤ (∑ ω, ∑ a, ∑ s, star ω a s) +
      119808 * (∑ ω, ∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ε * ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)))
    (hL : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  refine installed_population Us N pg X x1 (gridDest Δω dω tω xω G) (gridService Δω dω) tω xω
    Keep I L η (gridIE Δω dω tω xω G) P y D0 M A H0 Z Hu T Kc star Jx ε hX
    (coupled_grid Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0 eD eM eA budget hI hK hL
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
    unfold gridIE
    linarith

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
    -- the sign branch (R9)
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
    -- the verification branch (R9)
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
    -- the paid hits (cnt)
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
    (hI : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hK : 119808 * (∑ ω, ∑ a, ∑ s, Kc ω a s) ≤ (∑ ω, ∑ a, ∑ s, star ω a s) +
      119808 * (∑ ω, ∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ε * ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)))
    (hL : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  refine installed_population Us N pg X x1 (gridDestP Δω dω tω xω G) (gridServiceP Δω dω) tω xω
    Keep I L η (gridIEP Δω dω tω xω G) P y D0 M A H0 Z Hu T Kc star Jx ε hX
    (coupled_gridP Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0 eD eM eA budget hI hK hL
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

#print axioms installedPath2752_gates_pop
#print axioms installedPath2752_place_pop
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
