import ReaderSupply2752

/-! The reader path estimate (LeanRemaining2752.md row R10, ReaderPath2752.md (1)), in sum form
on the replicated population `Ω₀ × Fin H × Fin H`, `H = 2^128`, `W = |Ω₀| H²`.

`installedPath2752`:

    Σ X ≤ |{¬Us}| H² + Σ (T + 1_η) + W · launchDelta ε + W · 6 N f².

Dividing by `W` gives `E_inst X ≤ ε + E(T+η) + δ + 6 N f²` with `ε = |{¬Us}|/|Ω₀|`.

* The unusable copies are paid by `usable_split` (`X ≤ 1`).
* On the usable subtype `reader_pay` pays the kept wins: live hits on the original tape by the
  count bound `cnt`, uncached forms once by `J`, the core signal by `η`.
* Charges are extended by zero (any nonnegative extension) to `Ω₀`.
* The residual is `residual_blocks` on the whole of `Ω₀`.
* The fees: `E D₀ ≤ E H₀`, `E M ≤ γ E Z`, `E A ≤ E Hu` (ReaderPath §3, named estimates) and the
  pointwise budget `f J + H₀ + γ′ Z + Hu + f D⋆ ≤ T` (3).  The middle and inactive charges combine by
  `(1 + C f) γ ≤ γ′`, proved here for `γ = m/(1−24m)`, `m = ⌈2^64/131⌉/2^185`, `γ′ = (1+2^−60)γ`.
-/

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
set_option exponentiation.threshold 550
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

/-- `m = ⌈2^64/131⌉ / 2^185`. -/
def readerM : ℚ := ((2^64 + 130) / 131 : ℕ) / 2^185
def readerGamma : ℚ := readerM / (1 - 24 * readerM)
def readerGamma' : ℚ := (1 + 1/2^60) * readerGamma

theorem gamma_absorb : 0 ≤ readerGamma ∧
    (1 + 119808 * Short2755.Windows.floorQ) * readerGamma ≤ readerGamma' := by
  have m0 : 0 ≤ readerM := by unfold readerM; positivity
  have m1 : 24 * readerM < 1 := by unfold readerM; norm_num
  have g0 : 0 ≤ readerGamma := by unfold readerGamma; exact div_nonneg m0 (by linarith)
  refine ⟨g0, ?_⟩
  unfold readerGamma'
  apply mul_le_mul_of_nonneg_right _ g0
  unfold Short2755.Windows.floorQ
  norm_num

theorem sum_sub_le {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (F : Ω₀ → ℚ) (h0 : ∀ ω, 0 ≤ F ω) :
    (∑ ω : {ω // Us ω}, F ω.1) ≤ ∑ ω, F ω := by
  rw [← Fintype.sum_subtype_add_sum_subtype Us F]
  have : 0 ≤ ∑ ω : {ω // ¬ Us ω}, F ω.1 := Finset.sum_nonneg fun ω _ => h0 ω.1
  linarith

theorem sum3_sub_le {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) {H : ℕ} (g : Ω₀ → Fin H → Fin H → ℚ)
    (h0 : ∀ ω a s, 0 ≤ g ω a s) :
    (∑ ω : {ω // Us ω}, ∑ a, ∑ s, g ω.1 a s) ≤ ∑ ω, ∑ a, ∑ s, g ω a s :=
  sum_sub_le Us (fun ω => ∑ a, ∑ s, g ω a s) fun ω =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun s _ => h0 ω a s

theorem sum_floor_const (c : ℚ) :
    (∑ _a : Fin (2^128), ∑ _s : Fin (2^128), Short2755.Windows.floorQ * c) = 2^128 * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Short2755.Windows.floorQ
  push_cast
  ring

set_option exponentiation.threshold 1600 in
/-- **R10.**  ReaderPath (1) in sum form. -/
theorem installedPath2752 {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ) (pg : Programs sz)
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
    -- the residual (ReaderPath §4), with mid = M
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
  -- the residual
  have C1 := residual_blocks (2^128) Us I L Kc star M ε N hε hIb hKb hLb
  rw [c128] at C1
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

#print axioms gamma_absorb
#print axioms installedPath2752
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
