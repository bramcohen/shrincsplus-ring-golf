import ReaderGridPPop2752
import ReaderPopSuppliers2752
import Uniform2752ReaderGrid

/-! One population path for both gate types. -/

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
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (PairValues GridBounds castQ gridMean restAt lostMass Slot)
open _root_.Uniform2752.Reader.Prep (Tags)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1600

variable {sz : Sizes} {K : Type}

/-- Constructs `ReaderCharge.GridBounds` directly from `installedPath2752_pop` at `N = Q - 6` and
`ε = lostMass F T`. -/
theorem gridBounds_of_path_pop {K₀ Z₀ : Type} [Fintype Z₀] [DecidableEq K₀]
    (F : K₀ → Failures) (Tg : Tags K₀ Z₀) (Q : ℕ) (z : Option Tg.B → Slot (Q - 2))
    (hu : ∀ k, Tg.live k → usable (F k))
    {Ω₀ : Type} [Fintype Ω₀] [Nonempty Ω₀] (Us : Ω₀ → Prop)
    (X fee : PairValues Ω₀) (η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = lostMass F Tg * Fintype.card Ω₀)
    (source : castQ (gridMean (fun ω a s => fee ω a s + ind (η ω a s))) ≤
      ∑ b, castQ (Tg.w b) * restAt F Tg Q z hu b)
    (pg : Programs sz) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (hh : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Hash)
    (pp : {ω // Us ω} → Service sz (K × Coord)) (tt : {ω // Us ω} → Raw sz Bool)
    (xx : {ω // Us ω} → K × Coord → Label)
    (Keep I L : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (coupled : ∀ (ω : {ω // Us ω}) a s,
      Coupled pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) (Q - 6))
    (split : ∀ (ω : {ω // Us ω}) a s, SignSplitKG pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (fun _ => 1) (Keep ω.1 a s) (InputEvent ω a s) (I ω.1 a s) False (Q - 6))
    (descent : ∀ (ω : {ω // Us ω}) a s, DescentK pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (fun _ => 1) (Keep ω.1 a s) (InputEvent ω a s) (IGen (key a s) (pp ω) (tt ω) (xx ω) (Q - 6))
      False (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P [] y (Q - 6))
    (cnt : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, InputEvent ω a s i) ≤ D0 ω.1 a s + M ω.1 a s + A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω}, (J (states (xx ω) (pp ω) (tt ω) (Q - 6)) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ fee ω a s)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q - 6 : ℕ) : ℚ) * Short2755.Windows.floorQ^2)) :
    GridBounds F Tg Q z hu Us X fee η where
  count := count
  source := source
  path := by
    have p := installedPath2752_pop Us (Q - 6) pg X x1 hh pp tt xx Keep I L η InputEvent P y
      D0 M A H0 Z Hu fee Kc star Jx (lostMass F Tg) hX coupled split descent cnt hJ
      d0 m0 a0 z0 j0 eD eM eA budget count hI_pop hKb hL_pop
    simpa only [launchDelta] using p

theorem gridBounds_of_place_pop {V K₀ Z₀ : Type} [Fintype Z₀] [DecidableEq K₀]
    (F : K₀ → Failures) (Tg : Tags K₀ Z₀) (Q : ℕ) (z : Option Tg.B → Slot (Q - 2))
    (hu : ∀ k, Tg.live k → usable (F k))
    {Ω₀ : Type} [Fintype Ω₀] [Nonempty Ω₀] (Us : Ω₀ → Prop)
    (X fee : PairValues Ω₀) (η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = lostMass F Tg * Fintype.card Ω₀)
    (source : castQ (gridMean (fun ω a s => fee ω a s + ind (η ω a s))) ≤
      ∑ b, castQ (Tg.w b) * restAt F Tg Q z hu b)
    (pg : Programs sz) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp (Q - 6))
    (tω : {ω // Us ω} → Raw sz Bool) (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < Q - 6, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
            (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) (xω ω)
          (Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < Q - 6, IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) (gridIEP Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
      (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6)) False (I ω.1 a s ∨ L ω.1 a s)
      False (η ω.1 a s) P (xsA ω a s) (yA ω a s) (Q - 6))
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP Δω dω tω xω G ω a s j) →
      (∀ i ≤ Q - 6, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
            (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤
        D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤
        M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridServiceP Δω dω ω) (tω ω) (Q - 6)) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ fee ω a s)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q - 6 : ℕ) : ℚ) * Short2755.Windows.floorQ^2)) :
    GridBounds F Tg Q z hu Us X fee η := by
  refine gridBounds_of_path_pop F Tg Q z hu Us X fee η count source pg x1
    (gridDestP Δω dω tω xω G) (gridServiceP Δω dω) tω xω Keep I L
    (gridIEP Δω dω tω xω G) P y D0 M A H0 Z Hu Kc star Jx hX
    (coupled_gridP Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0
    eD eM eA budget hI_pop hKb hL_pop
  · intro ω a s
    exact signSplitKG_mono _ _ _ _ _ _ _ _ _ (Q - 6) (hIL ω a s)
      (signSplitKG_launch pg (key a s) _ _ (tω ω) (xω ω) (Q - 6) _ _ (Active ω a s) (Fits ω a s)
        (lastWriter ω a s) (fits ω a s))
  · intro ω a s
    exact descentK_reader pg (key a s) _ _ (tω ω) (xω ω) (Q - 6) _ _ _ _ _ P (xsA ω a s) (yA ω a s) y
      (so ω a s) (signal ω a s)
  · intro ω a s
    have c := cnt_four (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U (G ω a s).R (G ω a s).Q
      (G ω a s).zavail (G ω a s).M (G ω a s).hid (G ω a s).vs (G ω a s).fi (G ω a s).vo
      (G ω a s).un (G ω a s).pl (Q - 6)
    have := hD0 ω a s
    have := hM ω a s
    have := hA ω a s
    unfold gridIEP
    linarith

theorem gridBounds_of_gates_pop {V K₀ Z₀ : Type} [Fintype Z₀] [DecidableEq K₀]
    (F : K₀ → Failures) (Tg : Tags K₀ Z₀) (Q : ℕ) (z : Option Tg.B → Slot (Q - 2))
    (hu : ∀ k, Tg.live k → usable (F k))
    {Ω₀ : Type} [Fintype Ω₀] [Nonempty Ω₀] (Us : Ω₀ → Prop)
    (X fee : PairValues Ω₀) (η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = lostMass F Tg * Fintype.card Ω₀)
    (source : castQ (gridMean (fun ω a s => fee ω a s + ind (η ω a s))) ≤
      ∑ b, castQ (Tg.w b) * restAt F Tg Q z hu b)
    (pg : Programs sz) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp (Q - 6))
    (tω : {ω // Us ω} → Raw sz Bool) (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < Q - 6, real pg (key a s) (gridDest Δω dω tω xω G ω a s)
            (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) (xω ω)
          (Run (gridService Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < Q - 6, IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (Q - 6) (gridIE Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE Δω dω tω xω G ω a s)
      (IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) (Q - 6)) False (I ω.1 a s ∨ L ω.1 a s)
      False (η ω.1 a s) P (xsA ω a s) (yA ω a s) (Q - 6))
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIE Δω dω tω xω G ω a s j) →
      (∀ i ≤ Q - 6, real pg (key a s) (gridDest Δω dω tω xω G ω a s)
            (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤
        D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤
        M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < Q - 6, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridService Δω dω ω) (tω ω) (Q - 6)) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ fee ω a s)
    (hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q - 6 : ℕ) : ℚ) * Short2755.Windows.floorQ^2)) :
    GridBounds F Tg Q z hu Us X fee η := by
  refine gridBounds_of_path_pop F Tg Q z hu Us X fee η count source pg x1
    (gridDest Δω dω tω xω G) (gridService Δω dω) tω xω Keep I L
    (gridIE Δω dω tω xω G) P y D0 M A H0 Z Hu Kc star Jx hX
    (coupled_grid Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0
    eD eM eA budget hI_pop hKb hL_pop
  · intro ω a s
    exact signSplitKG_mono _ _ _ _ _ _ _ _ _ (Q - 6) (hIL ω a s)
      (signSplitKG_launch pg (key a s) _ _ (tω ω) (xω ω) (Q - 6) _ _ (Active ω a s) (Fits ω a s)
        (lastWriter ω a s) (fits ω a s))
  · intro ω a s
    exact descentK_reader pg (key a s) _ _ (tω ω) (xω ω) (Q - 6) _ _ _ _ _ P (xsA ω a s) (yA ω a s) y
      (so ω a s) (signal ω a s)
  · intro ω a s
    have c := cnt_four (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U (G ω a s).R (G ω a s).Q
      (G ω a s).zavail (G ω a s).M (G ω a s).hid (G ω a s).vs (G ω a s).fi (G ω a s).vo
      (G ω a s).un (G ω a s).pl (Q - 6)
    have := hD0 ω a s
    have := hM ω a s
    have := hA ω a s
    unfold gridIE
    linarith

#print axioms gridBounds_of_path_pop
#print axioms gridBounds_of_place_pop
#print axioms gridBounds_of_gates_pop
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
