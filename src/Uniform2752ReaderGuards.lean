import Uniform2752PlayerResidual

/-! The finite payment for the four-family reader (ReaderGuards2752.md §§3–4).

* `reader_pay` (§3): `pay_cases_keep_gk` at `w = 1`, FirstInactiveIssue `I`, HigherUnavailable
  and InactiveVerify `False`, UpperFail `I ∨ L`, InputEv `False`, OutputHit `η` and the empty
  digest list.  With an indexed-event count bound `ind (∃ i < n, InputEvent i) ≤ D₀ + M + A`,
  `Σ ind Keep ≤ Σ ind (residualR I L) + Σ (D₀ + M + A) + Σ ind η + H · Σ J`.
  The digest event drops by `event_nil`.
* `usable_split`: a `[0,1]` quantity summed over the whole population is at most its sum over the
  usable subtype plus `H²` times the number of unusable copies.
* `reader_final` (§4): combining (1) with `residual_sum` on the full population.

Inputs left (physical, ReaderGuards §2 and ReaderPath): the joint draw, coupling per pair,
`SignSplitKG`, `DescentK`, the count bound, and the three residual estimates.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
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

theorem ind_or_false (P : Prop) : ind (False ∨ P) ≤ ind P := by
  unfold ind
  by_cases h : P
  · rw [if_pos (Or.inr h), if_pos h]
  · rw [if_neg (by tauto), if_neg h]

theorem ind_or_not (P Q : Prop) (nq : ¬ Q) : ind (P ∨ Q) ≤ ind P := by
  unfold ind
  by_cases h : P
  · rw [if_pos (Or.inl h), if_pos h]
  · rw [if_neg (by tauto), if_neg h]

theorem reader_pay {Ω : Type} [Fintype Ω] (n : ℕ) (pg : Programs sz)
    (hh : Ω → Fin (2^128) → Fin (2^128) → Hash) (pp : Ω → Service sz (K × Coord))
    (tt : Ω → Raw sz Bool) (xx : Ω → K × Coord → Label)
    (Keep : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : Ω → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (I L η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Dc Mc Ac : Ω → Fin (2^128) → Fin (2^128) → ℚ)
    (coupled : ∀ ω a s, Coupled pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) n)
    (split : ∀ ω a s, SignSplitKG pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (fun _ => 1)
      (Keep ω a s) (InputEvent ω a s) (I ω a s) False n)
    (descent : ∀ ω a s, DescentK pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (fun _ => 1)
      (Keep ω a s) (InputEvent ω a s) (IGen (key a s) (pp ω) (tt ω) (xx ω) n) False
      (I ω a s ∨ L ω a s) False (η ω a s) P [] y n)
    (cnt : ∀ ω a s, ind (∃ i < n, InputEvent ω a s i) ≤ Dc ω a s + Mc ω a s + Ac ω a s) :
    (∑ ω, ∑ a, ∑ s, ind (Keep ω a s)) ≤
      (∑ ω, ∑ a, ∑ s, ind (residualR (I ω a s) (L ω a s))) +
        (∑ ω, ∑ a, ∑ s, (Dc ω a s + Mc ω a s + Ac ω a s)) +
        (∑ ω, ∑ a, ∑ s, ind (η ω a s)) +
        (2^128 : ℕ) * ∑ ω, (J (states (xx ω) (pp ω) (tt ω) n) : ℚ) := by
  have h := pay_cases_keep_gk n (fun _ => pg) hh pp tt xx (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) Keep InputEvent I (fun _ _ _ => False) (fun _ _ _ => False)
    (fun ω a s => I ω a s ∨ L ω a s) (fun _ _ _ => False) η (fun _ _ _ => P) (fun _ _ _ => [])
    (fun _ _ _ => y) coupled split descent
  simp only at h
  refine le_trans (le_of_eq ?_) (le_trans h ?_)
  · rfl
  · have u : (∑ ω, ∑ a, ∑ s, ind (False ∨ ∃ i < n, InputEvent ω a s i)) ≤
        ∑ ω, ∑ a, ∑ s, (Dc ω a s + Mc ω a s + Ac ω a s) :=
      Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ =>
        (ind_or_false _).trans (cnt ω a s)
    have b : (∑ ω, ∑ a, ∑ s, ind (η ω a s ∨
          Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P [] y)) ≤
        ∑ ω, ∑ a, ∑ s, ind (η ω a s) :=
      Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ =>
        ind_or_not _ _ (event_nil P y)
    have r : (∑ ω, ∑ a, ∑ s, ind (I ω a s ∨ False ∨ False ∨ (I ω a s ∨ L ω a s))) =
        ∑ ω, ∑ a, ∑ s, ind (residualR (I ω a s) (L ω a s)) := rfl
    linarith

theorem usable_split {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (H : ℕ)
    (X : Ω₀ → Fin H → Fin H → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (∑ ω : {ω // Us ω}, ∑ a, ∑ s, X ω.1 a s) +
        (Fintype.card {ω // ¬ Us ω} : ℚ) * (H * H) := by
  rw [← Fintype.sum_subtype_add_sum_subtype Us]
  have b : (∑ ω : {ω // ¬ Us ω}, ∑ a, ∑ s, X ω.1 a s) ≤
      ∑ _ω : {ω // ¬ Us ω}, ((H : ℚ) * H) := by
    apply Finset.sum_le_sum
    intro ω _
    calc (∑ a, ∑ s, X ω.1 a s) ≤ ∑ _a : Fin H, ∑ _s : Fin H, (1 : ℚ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => x1 _ a s
      _ = (H : ℚ) * H := by simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  linarith

theorem reader_final (SX U0 SR Sch Seta SJ Sstar Smid W ε : ℚ) (N : ℕ)
    (h1 : SX ≤ U0 + SR + Sch + Seta + SJ)
    (h2 : SR ≤ Short2755.Windows.floorQ * Sstar + 119808 * Short2755.Windows.floorQ * Smid +
      W * launchDelta ε + W * (6 * N * Short2755.Windows.floorQ^2)) :
    SX ≤ U0 + (Sch + Seta + SJ) + Short2755.Windows.floorQ * Sstar +
      119808 * Short2755.Windows.floorQ * Smid + W * launchDelta ε +
      W * (6 * N * Short2755.Windows.floorQ^2) := by
  linarith

#print axioms reader_pay
#print axioms usable_split
#print axioms reader_final
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
