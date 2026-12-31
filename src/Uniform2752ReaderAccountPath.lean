import ReaderPathPop2752
import Uniform2752ReaderAccountTotals

/-! Use the concrete account on the R10 path. The common service
determines the seed count. The three live fee sums use the same account. -/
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
set_option exponentiation.threshold 10000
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

theorem account_path {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ) (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (hh : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Hash)
    (pp : {ω // Us ω} → Service sz (K × Coord)) (tt : {ω // Us ω} → Raw sz Bool)
    (xx : {ω // Us ω} → K × Coord → Label)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (acc : Ω₀ → Fin (2^128) → Fin (2^128) → ReaderService.Account)
    (T Kc : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (ε : ℚ)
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
      ind (∃ i < N, InputEvent ω a s i) ≤
        (acc ω.1 a s).D0 + (acc ω.1 a s).M + (acc ω.1 a s).A)
    (hJ : ∀ (ω : {ω // Us ω}) a s,
      (J (states (xx ω) (pp ω) (tt ω) N) : ℚ) ≤ (acc ω.1 a s).Jx)
    (nn : ∀ ω a s, (acc ω a s).Nonnegative)
    (paid : ∀ ω a s, (acc ω a s).charge ≤ T ω a s)
    (eD : (∑ ω, ∑ a, ∑ s, (acc ω a s).D0) ≤ ∑ ω, ∑ a, ∑ s, (acc ω a s).H0)
    (eM : (∑ ω, ∑ a, ∑ s, (acc ω a s).M) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, (acc ω a s).Z)
    (eA : (∑ ω, ∑ a, ∑ s, (acc ω a s).A) ≤ ∑ ω, ∑ a, ∑ s, (acc ω a s).Hu)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, (acc ω a s).star) +
      119808 * (∑ a, ∑ s, (acc ω a s).M) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤
      ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  let seeds := fun ω : {ω // Us ω} => J (states (xx ω) (pp ω) (tt ω) N)
  have c128 : ((2^128 : ℕ) : ℚ) = 2^128 := by norm_num
  have hi := hI_pop_of_blocks (2^128) I Kc hIb
  have hl := hL_pop_of_blocks (2^128) N L hLb
  rw [c128] at hi hl
  exact installedPath2752_pop Us N pg X x1 hh pp tt xx Keep I L η InputEvent P y
    (fun ω a s => (acc ω a s).D0) (fun ω a s => (acc ω a s).M)
    (fun ω a s => (acc ω a s).A) (fun ω a s => (acc ω a s).H0)
    (fun ω a s => (acc ω a s).Z) (fun ω a s => (acc ω a s).Hu)
    T Kc (fun ω a s => (acc ω a s).star) (ReaderService.Account.shared Us seeds)
    ε hX coupled split descent cnt
    (fun ω => (ReaderService.Account.shared_live Us seeds ω).symm.le)
    (fun ω a s => (nn ω a s).1) (fun ω a s => (nn ω a s).2.1)
    (fun ω a s => (nn ω a s).2.2.1) (fun ω a s => (nn ω a s).2.2.2.1)
    (ReaderService.Account.shared_nn Us seeds)
    eD eM eA (ReaderService.Account.shared_budget Us seeds acc T nn hJ paid) hε hi hKb hl

#print axioms account_path
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
