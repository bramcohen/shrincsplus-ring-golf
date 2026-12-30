import ReaderPath2752

/-! The population version of ReaderPath2752.installedPath2752.
Only the seed calculation conditions on a fixed usable exterior.
Residual estimates may average over the whole population, including
the suffix tape. See ReaderPopulationPath2752.md. -/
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

theorem installed_population {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ) (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (hh : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Hash)
    (pp : {ω // Us ω} → Service sz (K × Coord)) (tt : {ω // Us ω} → Raw sz Bool)
    (xx : {ω // Us ω} → K × Coord → Label)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    -- the usable sample
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (coupled : ∀ (ω : {ω // Us ω}) a s,
      Coupled pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) N)
    (split : ∀ (ω : {ω // Us ω}) a s, SignSplitKG pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (fun _ => 1) (Keep ω.1 a s) (InputEvent ω a s) (I ω.1 a s) False N)
    (descent : ∀ (ω : {ω // Us ω}) a s, DescentK pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (fun _ => 1) (Keep ω.1 a s) (InputEvent ω a s) (IGen (key a s) (pp ω) (tt ω) (xx ω) N) False
      (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P [] y N)
    (cnt : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, InputEvent ω a s i) ≤ D0 ω.1 a s + M ω.1 a s + A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω}, (J (states (xx ω) (pp ω) (tt ω) N) : ℚ) ≤ Jx ω.1)
    -- extension by zero: nonnegative charges on the whole population
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    -- the live fees (ReaderPath §3)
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
  -- unusable copies
  have A1 : (∑ ω, ∑ a, ∑ s, X ω a s) ≤ (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) +
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) := by
    have := usable_split Us (2^128) X x1
    have c : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
    rw [c] at this
    exact this
  -- the usable sum
  have A2 : (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) ≤
      ∑ ω : {ω // Us ω}, ∑ a, ∑ s, ind (Keep ω.1 a s) :=
    Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ =>
      hX ω a s
  have A3 := reader_pay N pg hh pp tt xx (fun ω => Keep ω.1) InputEvent (fun ω => I ω.1)
    (fun ω => L ω.1) (fun ω => η ω.1) P y (fun ω => D0 ω.1) (fun ω => M ω.1) (fun ω => A ω.1)
    coupled split descent cnt
  have c128 : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
  rw [c128] at A3
  -- extension by zero
  have B1 := sum3_sub_le Us (fun ω a s => ind (residualR (I ω a s) (L ω a s)))
    (fun _ _ _ => ind_nn _)
  have B2 := sum3_sub_le Us (fun ω a s => D0 ω a s + M ω a s + A ω a s)
    (fun ω a s => by have := d0 ω a s; have := m0 ω a s; have := a0 ω a s; linarith)
  have B3 := sum3_sub_le Us (fun ω a s => ind (η ω a s)) (fun _ _ _ => ind_nn _)
  have B4 : (∑ ω : {ω // Us ω}, (J (states (xx ω) (pp ω) (tt ω) N) : ℚ)) ≤ ∑ ω, Jx ω :=
    (Finset.sum_le_sum fun ω _ => hJ ω).trans (sum_sub_le Us Jx j0)
  -- Average the residual over every coordinate, including the tape.
  have r := residual_sum (Z := Ω₀ × Fin (2^128) × Fin (2^128))
    (fun z => I z.1 z.2.1 z.2.2) (fun z => L z.1 z.2.1 z.2.2)
    (fun z => Kc z.1 z.2.1 z.2.2) (fun z => star z.1 z.2.1 z.2.2)
    (fun z => M z.1 z.2.1 z.2.2) ε N
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, c128] at r
  have C1 := r hI hK hL
  -- the fees
  have F1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
    Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => budget ω a s
  simp only [Finset.sum_add_distrib] at F1
  have Fj : (∑ ω, ∑ a : Fin (2^128), ∑ s : Fin (2^128), Short2755.Windows.floorQ * Jx ω) =
      2^128 * ∑ ω, Jx ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => sum_floor_const (Jx ω)
  have Fz : (∑ ω, ∑ a, ∑ s, readerGamma' * Z ω a s) = readerGamma' * ∑ ω, ∑ a, ∑ s, Z ω a s := by
    simp only [Finset.mul_sum]
  have Fs : (∑ ω, ∑ a, ∑ s, Short2755.Windows.floorQ * star ω a s) =
      Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, star ω a s := by
    simp only [Finset.mul_sum]
  rw [Fj, Fz, Fs] at F1
  have G1 : (∑ ω, ∑ a, ∑ s, (D0 ω a s + M ω a s + A ω a s)) =
      (∑ ω, ∑ a, ∑ s, D0 ω a s) + (∑ ω, ∑ a, ∑ s, M ω a s) + ∑ ω, ∑ a, ∑ s, A ω a s := by
    simp only [Finset.sum_add_distrib]
  have G2 : (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) =
      (∑ ω, ∑ a, ∑ s, T ω a s) + ∑ ω, ∑ a, ∑ s, ind (η ω a s) := by
    simp only [Finset.sum_add_distrib]
  -- the middle and inactive charges
  obtain ⟨g0, gab⟩ := gamma_absorb
  have zs : 0 ≤ ∑ ω, ∑ a, ∑ s, Z ω a s :=
    Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun s _ => z0 ω a s
  have cf : 0 ≤ 1 + 119808 * Short2755.Windows.floorQ := by
    unfold Short2755.Windows.floorQ; norm_num
  have H1 := mul_le_mul_of_nonneg_left eM cf
  have H2 := mul_le_mul_of_nonneg_right gab zs
  have e1 : (1 + 119808 * Short2755.Windows.floorQ) * (readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s) =
      (1 + 119808 * Short2755.Windows.floorQ) * readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by ring
  rw [G2]
  have j2 := mul_le_mul_of_nonneg_left B4 (by norm_num : (0 : ℚ) ≤ 2^128)
  linarith [A1, A2, A3, B1, B2, B3, C1, F1, G1, eD, eA, H1, H2, e1, j2]

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
