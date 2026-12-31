import ReaderGridPPop2752
import ReaderPopSuppliers2752
import Uniform2752ReaderGrid

/-! Population consumer migration and end-to-end R9+R10 wiring (`ReaderPopulation2752.md`).

* `installedPath2752_place_assembled_pop`: wires `installedPath2752_place_pop` directly to the three
  R9 population/pointwise suppliers — `hI_pop_of_dest_fibers` (destination deleted-tuple fibre),
  `hKb_of_markers` (pointwise deterministic marker injection at each `ω`), and
  `hL_pop_of_preExchange` (pre-exchange tape factor `E₀ × Tp N ≃ Ω₀`).
* `gridBounds_of_path_pop`, `gridBounds_of_gates_pop`, `gridBounds_of_place_pop`: migrate the
  top-level `ReaderCharge.GridBounds` consumer (`Uniform2752ReaderGrid`, consumed by
  `Uniform2752ReaderAssembly`, `Uniform2752ReaderPhysical`, and `Uniform2752ReaderLogAssembly`)
  from the pointwise path wrappers onto `installedPath2752_pop`, `installedPath2752_gates_pop`, and
  `installedPath2752_place_pop` at `N = Q - 6` and `ε = lostMass F T`.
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

/-- Assembled `ReaderGateP` population path bound combining `installedPath2752_place_pop` with
`hI_pop_of_dest_fibers` (destination deleted-tuple fibre), `hKb_of_markers` (pointwise marker
injection), and `hL_pop_of_preExchange` (pre-exchange tape factor). -/
theorem installedPath2752_place_assembled_pop {V Ω₀ E₀ Z_dest P_place : Type}
    [Fintype Ω₀] [Fintype E₀] [Fintype Z_dest] [Fintype P_place]
    (Us : Ω₀ → Prop) (UsE : E₀ → Prop) (N : ℕ) (hN : N ≤ 2^127) (pg : Programs sz)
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
    (D0 M A H0 Z Hu T star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ)
    (Pp : Ω₀ → Fin (2^128) → Fin (2^128) → P_place → Prop)
    (Jx : Ω₀ → ℚ) (ε : ℚ)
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
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (s0 : ∀ ω a s, 0 ≤ star ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    -- `hIb` via destination deleted-tuple fibres
    (destEquiv : Z_dest ≃ Ω₀ × Fin (2^128) × Fin (2^128))
    (I_dest Bad : Z_dest → Prop) (Pp_dest Ip_dest : Z_dest → P_place → Prop)
    (Base Vp : P_place → Type) [∀ p, Fintype (Base p)] [∀ p, Fintype (Vp p)]
    (splitP : ∀ p, Base p × Vp p ≃ Z_dest) (BaseGood : ∀ p, Base p → Prop)
    (hI_tr : ∀ z : Z_dest, I (destEquiv z).1 (destEquiv z).2.1 (destEquiv z).2.2 → I_dest z)
    (hKc_tr : ∀ z : Z_dest,
      kcOf (Pp_dest z) ≤ kcOf (Pp (destEquiv z).1 (destEquiv z).2.1 (destEquiv z).2.2))
    (hBad : (∑ z : Z_dest, ind (Bad z)) ≤ (Fintype.card Z_dest : ℚ) / 2^1500)
    (hCov : ∀ z, I_dest z → Bad z ∨ ∃ p, BaseGood p ((splitP p).symm z).1 ∧ Ip_dest z p)
    (hPp : ∀ p (b : Base p) (v : Vp p), BaseGood p b → Pp_dest (splitP p (b, v)) p)
    (hRep : ∀ p (b : Base p), BaseGood p b →
      (∑ v : Vp p, ind (Ip_dest (splitP p (b, v)) p)) ≤
        119808 * Short2755.Windows.floorQ * (Fintype.card (Vp p) : ℚ))
    -- `hKb` pointwise per exterior `ω`
    (hun : ∀ ω, ¬ Us ω → ∀ a s, 119808 * kcOf (Pp ω a s) ≤ 3115008 * 2^40)
    (hus : ∀ ω, Us ω → ∀ a s, 119808 * kcOf (Pp ω a s) ≤ star ω a s + 119808 * M ω a s)
    -- `hLb` via pre-exchange tape factor
    (equiv : E₀ × Tp N ≃ Ω₀)
    (hUs : ∀ e d, Us (equiv (e, d)) → UsE e)
    (hL_off : ∀ ω a s, ¬ Us ω → ¬ L ω a s)
    (Nonterm : {e : E₀ // UsE e} → Fin (2^128) → Fin (2^128) → Fin N → Tp N → Prop)
    (PairEv : {e : E₀ // UsE e} → Fin (2^128) → Fin (2^128) → Fin N → Fin N → Tp N → Prop)
    (hcov : ∀ (e : {e : E₀ // UsE e}) a s d, L (equiv (e.1, d)) a s →
      (∃ i, Nonterm e a s i d) ∨ ∃ v u : Fin N, v < u ∧ PairEv e a s v u d)
    (hnt : ∀ (e : {e : E₀ // UsE e}) a s (i : Fin N),
      (∑ d : Tp N, ind (Nonterm e a s i d)) ≤
        Short2755.Windows.floorQ^2 * (Fintype.card (Tp N) : ℚ))
    (hpair : ∀ (e : {e : E₀ // UsE e}) a s (v u : Fin N), v < u →
      (∑ d : Tp N, ind (PairEv e a s v u d)) ≤
        Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp N) : ℚ)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  have c128 : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
  have hIp := hI_pop_of_dest_fibers (H := 2^128) destEquiv I
    (fun ω a s => kcOf (Pp ω a s)) I_dest Bad Pp_dest Ip_dest Base Vp splitP BaseGood
    hI_tr hKc_tr hBad hCov hPp hRep
  have hLp := hL_pop_of_preExchange (H := 2^128) Us UsE equiv hN L hUs hL_off
    Nonterm PairEv hcov hnt hpair
  rw [c128] at hIp hLp
  exact installedPath2752_place_pop Us N pg X x1 Δω dω tω xω G hΔ hk Keep I L η P y Active Fits
    xsA yA D0 M A H0 Z Hu T (fun ω a s => kcOf (Pp ω a s)) star Jx ε hX lastWriter fits hIL so
    signal hD0 hM hA hJ d0 m0 a0 z0 j0 eD eM eA budget hε hIp
    (hKb_of_markers (H := 2^128) Us Pp star M s0 m0 hun hus) hLp

/-! ### Top-level `ReaderCharge.GridBounds` consumer migration (`N = Q - 6`, `ε = lostMass F T`) -/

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

/-- Constructs `ReaderCharge.GridBounds` directly from `installedPath2752_place_pop` (`ReaderGateP`)
at `N = Q - 6` and `ε = lostMass F T`. -/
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
    GridBounds F Tg Q z hu Us X fee η where
  count := count
  source := source
  path := by
    have p := installedPath2752_place_pop Us (Q - 6) pg X x1 Δω dω tω xω G hΔ hk Keep I L η P y
      Active Fits xsA yA D0 M A H0 Z Hu fee Kc star Jx (lostMass F Tg) hX lastWriter fits hIL so
      signal hD0 hM hA hJ d0 m0 a0 z0 j0 eD eM eA budget count hI_pop hKb hL_pop
    simpa only [launchDelta] using p

/-- Constructs `ReaderCharge.GridBounds` directly from `installedPath2752_gates_pop` (`ReaderGateOff`)
at `N = Q - 6` and `ε = lostMass F T`. -/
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
    GridBounds F Tg Q z hu Us X fee η where
  count := count
  source := source
  path := by
    have p := installedPath2752_gates_pop Us (Q - 6) pg X x1 Δω dω tω xω G hΔ hk Keep I L η P y
      Active Fits xsA yA D0 M A H0 Z Hu fee Kc star Jx (lostMass F Tg) hX lastWriter fits hIL so
      signal hD0 hM hA hJ d0 m0 a0 z0 j0 eD eM eA budget count hI_pop hKb hL_pop
    simpa only [launchDelta] using p

#print axioms installedPath2752_place_assembled_pop
#print axioms gridBounds_of_path_pop
#print axioms gridBounds_of_place_pop
#print axioms gridBounds_of_gates_pop
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
