import ReaderResidual2752

/-! Population-summed reader path estimate (`ReaderPopulation2752.md`, `ReaderPath2752.md` (1)).

* `hI_pop_of_blocks`, `hL_pop_of_blocks`, `residual_blocks_of_pop`: summing per-exterior `hIb` and
  `hLb` over `ω : Ω₀` recovers the population premises `hI_pop` and `hL_pop` of `residual_pop`.
* `installedPath2752_pop`: `installedPath2752` factored through `residual_pop`, taking
  population-summed `hI_pop` and `hL_pop` alongside per-exterior `hKb`.
* `installedPath2752_of_pop`, `installedPath2752_gates_of_pop`: the pointwise interfaces follow as
  corollaries by summing `hIb` and `hLb` over `ω`.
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
theorem hI_pop_of_blocks {Ω₀ : Type} [Fintype Ω₀] (H : ℕ)
    (I : Ω₀ → Fin H → Fin H → Prop) (Kc : Ω₀ → Fin H → Fin H → ℚ)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ (H * H : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s) :
    (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s := by
  have s := sum_le_sum fun ω (_ : ω ∈ univ) => hIb ω
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at s
  have e : (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H / 2^1500) =
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) / 2^1500 := by ring
  linarith

theorem hL_pop_of_blocks {Ω₀ : Type} [Fintype Ω₀] (H N : ℕ)
    (L : Ω₀ → Fin H → Fin H → Prop)
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤
      (H * H : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) * (6 * N * Short2755.Windows.floorQ^2) := by
  have s := sum_le_sum fun ω (_ : ω ∈ univ) => hLb ω
  rw [sum_const, card_univ, nsmul_eq_mul] at s
  have e : (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H * (6 * N * Short2755.Windows.floorQ^2)) =
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) * (6 * N * Short2755.Windows.floorQ^2) := by ring
  linarith

set_option exponentiation.threshold 1600 in
theorem residual_blocks_of_pop {Ω₀ : Type} [Fintype Ω₀] (H : ℕ) (Us : Ω₀ → Prop)
    (I L : Ω₀ → Fin H → Fin H → Prop) (Kc star mid : Ω₀ → Fin H → Fin H → ℚ) (ε : ℚ) (N : ℕ)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ (H * H : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, mid ω a s) + 3115008 * 2^40 * (H * H : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤ (H * H : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, ind (residualR (I ω a s) (L ω a s))) ≤
      Short2755.Windows.floorQ * (∑ ω, ∑ a, ∑ s, star ω a s) +
        119808 * Short2755.Windows.floorQ * (∑ ω, ∑ a, ∑ s, mid ω a s) +
        ((Fintype.card Ω₀ : ℚ) * (H * H)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (H * H)) * (6 * N * Short2755.Windows.floorQ^2) :=
  residual_pop H Us I L Kc star mid ε N hε (hI_pop_of_blocks H I Kc hIb) hKb
    (hL_pop_of_blocks H N L hLb)

set_option exponentiation.threshold 1600 in
/-- **R10 (population form).** `installedPath2752` factored through `residual_pop`, consuming
population-summed `hI_pop` and `hL_pop` alongside per-exterior `hKb`. -/
theorem installedPath2752_pop {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ) (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (hh : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Hash)
    (pp : {ω // Us ω} → Service sz (K × Coord)) (tt : {ω // Us ω} → Raw sz Bool)
    (xx : {ω // Us ω} → K × Coord → Label)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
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
  have c128 : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
  have A1 : (∑ ω, ∑ a, ∑ s, X ω a s) ≤ (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) +
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) := by
    have := usable_split Us (2^128) X x1
    rwa [c128] at this
  have A2 : (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) ≤
      ∑ ω : {ω // Us ω}, ∑ a, ∑ s, ind (Keep ω.1 a s) :=
    sum_le_sum fun ω _ => sum_le_sum fun a _ => sum_le_sum fun s _ => hX ω a s
  have A3 := reader_pay N pg hh pp tt xx (fun ω => Keep ω.1) InputEvent (fun ω => I ω.1)
    (fun ω => L ω.1) (fun ω => η ω.1) P y (fun ω => D0 ω.1) (fun ω => M ω.1) (fun ω => A ω.1)
    coupled split descent cnt
  rw [c128] at A3
  have B1 := sum3_sub_le Us (fun ω a s => ind (residualR (I ω a s) (L ω a s))) (fun _ _ _ => ind_nn _)
  have B2 := sum3_sub_le Us (fun ω a s => D0 ω a s + M ω a s + A ω a s)
    (fun ω a s => by have := d0 ω a s; have := m0 ω a s; have := a0 ω a s; linarith)
  have B3 := sum3_sub_le Us (fun ω a s => ind (η ω a s)) (fun _ _ _ => ind_nn _)
  have B4 : (∑ ω : {ω // Us ω}, (J (states (xx ω) (pp ω) (tt ω) N) : ℚ)) ≤ ∑ ω, Jx ω :=
    (sum_le_sum fun ω _ => hJ ω).trans (sum_sub_le Us Jx j0)
  have C1 := residual_pop (2^128) Us I L Kc star M ε N hε (by rwa [c128]) hKb (by rwa [c128])
  rw [c128] at C1
  have F1 := sum_le_sum fun ω (_ : ω ∈ univ) =>
    sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun s (_ : s ∈ univ) => budget ω a s
  simp only [sum_add_distrib] at F1
  have Fj : (∑ ω, ∑ a : Fin (2^128), ∑ s : Fin (2^128), Short2755.Windows.floorQ * Jx ω) =
      2^128 * ∑ ω, Jx ω := by
    rw [mul_sum]; exact sum_congr rfl fun ω _ => sum_floor_const (Jx ω)
  have Fz : (∑ ω, ∑ a, ∑ s, readerGamma' * Z ω a s) = readerGamma' * ∑ ω, ∑ a, ∑ s, Z ω a s := by
    simp only [mul_sum]
  have Fs : (∑ ω, ∑ a, ∑ s, Short2755.Windows.floorQ * star ω a s) =
      Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, star ω a s := by
    simp only [mul_sum]
  rw [Fj, Fz, Fs] at F1
  have G1 : (∑ ω, ∑ a, ∑ s, (D0 ω a s + M ω a s + A ω a s)) =
      (∑ ω, ∑ a, ∑ s, D0 ω a s) + (∑ ω, ∑ a, ∑ s, M ω a s) + ∑ ω, ∑ a, ∑ s, A ω a s := by
    simp only [sum_add_distrib]
  have G2 : (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) =
      (∑ ω, ∑ a, ∑ s, T ω a s) + ∑ ω, ∑ a, ∑ s, ind (η ω a s) := by
    simp only [sum_add_distrib]
  obtain ⟨_, gab⟩ := gamma_absorb
  have zs : 0 ≤ ∑ ω, ∑ a, ∑ s, Z ω a s :=
    sum_nonneg fun ω _ => sum_nonneg fun a _ => sum_nonneg fun s _ => z0 ω a s
  have cf : 0 ≤ 1 + 119808 * Short2755.Windows.floorQ := by
    unfold Short2755.Windows.floorQ; norm_num
  have H1 := mul_le_mul_of_nonneg_left eM cf
  have H2 := mul_le_mul_of_nonneg_right gab zs
  have e1 : (1 + 119808 * Short2755.Windows.floorQ) * (readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s) =
      (1 + 119808 * Short2755.Windows.floorQ) * readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by ring
  rw [G2]
  have j2 := mul_le_mul_of_nonneg_left B4 (by norm_num : (0 : ℚ) ≤ 2^128)
  linarith [A1, A2, A3, B1, B2, B3, C1, F1, G1, eD, eA, H1, H2, e1, j2]

set_option exponentiation.threshold 1600 in
/-- The pointwise `installedPath2752` interface as a corollary of `installedPath2752_pop`. -/
theorem installedPath2752_of_pop {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ) (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (hh : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Hash)
    (pp : {ω // Us ω} → Service sz (K × Coord)) (tt : {ω // Us ω} → Raw sz Bool)
    (xx : {ω // Us ω} → K × Coord → Label)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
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
  exact installedPath2752_pop Us N pg X x1 hh pp tt xx Keep I L η InputEvent P y
    D0 M A H0 Z Hu T Kc star Jx ε hX coupled split descent cnt hJ d0 m0 a0 z0 j0
    eD eM eA budget hε hIp hKb hLp

#print axioms hI_pop_of_blocks
#print axioms hL_pop_of_blocks
#print axioms residual_blocks_of_pop
#print axioms installedPath2752_pop
#print axioms installedPath2752_of_pop
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
