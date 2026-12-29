import Uniform2752PlayerPathCases

/-! The three guards of the referee on `Uniform2752PlayerPathCases`.

* `SignSplitK` is `SignSplit` with three guards: a kept installation (`Keep`, the retained win
  indicator of Uniform2754WorkerThreeIssueLog.md §1 and Uniform2754WorkerThreePlayerPath.md §4.2),
  a counted win `0 < w (real ...)` (Uniform2754WorkerThreeLaunchPrice.md §2.1 (3) and §3.1), and no
  earlier input event (the `I_p` of LaunchPrice §3.1).
* `pay_cases_keep` is `pay_cases` with `W = if Keep then w (real ...) else 0`.  Each guard that
  fails gives `W ≤ 0` or `U = 1`, so the guarded split is enough.  `R`, `U` and `B` are as before.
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

/-- **Named input**, guarded (referee on `PlayerPathCases`: Uniform2754WorkerThreeLaunchPrice.md
§§2.1 (3) and 3.1, Uniform2754WorkerThreeDeepRead.md §5.2, Uniform2754WorkerThreeIssueLog.md §1).
On a kept installation (`Keep`), with a counted win on the real walk and no earlier input event,
a first differing sign is a first inactive issuing place or has unavailable higher data. -/
def SignSplitK (pg : Programs sz) (sk : SecretKey) (h : Hash) (p : Service sz (K × Coord))
    (t : Raw sz Bool) (x : K × Coord → Label) (w : RunState sz (K × Coord) → ℚ)
    (Keep : Prop) (InputEvent : ℕ → Prop) (FirstInactiveIssue HigherUnavailable : Prop)
    (n : ℕ) : Prop :=
  Keep → 0 < w (real pg sk h p t n) → (¬ ∃ j < n, InputEvent j) →
    RSign pg sk h p t x n → FirstInactiveIssue ∨ HigherUnavailable

/-- `pay_cases` with the retained win indicator `W = if Keep then w (real ...) else 0` and the
guarded `SignSplitK`.  `R`, `U` and `B` are as in `pay_cases`. -/
theorem pay_cases_keep {Ω : Type} [Fintype Ω] (n : ℕ) (pg : Ω → Programs sz)
    (hh : Ω → Fin (2^128) → Fin (2^128) → Hash) (pp : Ω → Service sz (K × Coord))
    (tt : Ω → Raw sz Bool) (xx : Ω → K × Coord → Label)
    (w : RunState sz (K × Coord) → ℚ) (w0 : ∀ z, 0 ≤ w z) (w1 : ∀ z, w z ≤ 1)
    (Keep : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : Ω → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (FirstInactiveIssue HigherUnavailable InactiveVerify UpperFail InputEv OutputHit :
      Ω → Fin (2^128) → Fin (2^128) → Prop)
    (P : Ω → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.DigestP.Point)
    (xs : Ω → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (y : Ω → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (coupled : ∀ ω a s, Coupled (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) n)
    (split : ∀ ω a s, SignSplitK (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) w (Keep ω a s)
      (InputEvent ω a s) (FirstInactiveIssue ω a s) (HigherUnavailable ω a s) n)
    (descent : ∀ ω a s, Descent (pp ω) (tt ω) (xx ω) w (InactiveVerify ω a s) (UpperFail ω a s)
      (InputEv ω a s) (OutputHit ω a s) (P ω a s) (xs ω a s) (y ω a s) n) :
    let W := fun ω a s => if Keep ω a s then w (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n) else 0
    let R := fun ω a s => FirstInactiveIssue ω a s ∨ HigherUnavailable ω a s ∨
      InactiveVerify ω a s ∨ UpperFail ω a s
    let U := fun ω a s => ind (InputEv ω a s ∨ ∃ i < n, InputEvent ω a s i)
    let B := fun ω a s => OutputHit ω a s ∨
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event (P ω a s) (xs ω a s) (y ω a s)
    (∑ ω, ∑ a, ∑ s, W ω a s) ≤
      (∑ ω, ∑ a, ∑ s, ind (R ω a s)) + (∑ ω, ∑ a, ∑ s, U ω a s) +
        (∑ ω, ∑ a, ∑ s, ind (B ω a s)) +
        (2^128 : ℕ) * ∑ ω, (J (states (xx ω) (pp ω) (tt ω) n) : ℚ) := by
  intro W R U B
  apply pay (2^128) (fun ω => states (xx ω) (pp ω) (tt ω) n) W U R B
  intro ω a s
  have nR := ind_nn (R ω a s)
  have nU : 0 ≤ U ω a s := ind_nn _
  have nB := ind_nn (B ω a s)
  have nI := ind_nn (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨
    s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n))
  have wr := w1 (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
  show (if Keep ω a s then _ else 0) ≤ _
  by_cases kp : Keep ω a s
  swap
  · rw [if_neg kp]; linarith
  rw [if_pos kp]
  by_cases pos : 0 < w (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
  swap
  · linarith
  by_cases ie : ∃ j < n, InputEvent ω a s j
  · have u1 : U ω a s = 1 := ind_one (Or.inr ie)
    linarith
  have i := incl_real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n w w0 w1
  have hU : ind (InputEv ω a s) ≤ U ω a s := by
    show ind _ ≤ ind _
    unfold ind
    by_cases e : InputEv ω a s
    · rw [if_pos e, if_pos (Or.inl e)]
    · rw [if_neg e]
      split <;> norm_num
  have v := svc_of_descent (pp ω) (tt ω) (xx ω) w w1 _ _ _ _ _ _ _ n (descent ω a s)
    (U ω a s) hU (ind_nn _)
  have hI : ind (IGen (key a s) (pp ω) (tt ω) (xx ω) n) =
      ind (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨ s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n)) := by
    unfold ind IGen
    rw [key_lo, key_hi]
  rw [hI] at i
  by_cases ra : RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
  · have u1 : U ω a s = 1 :=
      ind_one (Or.inr (rask_input _ _ _ _ _ _ _ n (coupled ω a s) ra))
    linarith
  by_cases rs : RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
  · have r1 : ind (R ω a s) = 1 := by
      apply ind_one
      rcases split ω a s kp pos ie rs with f | f
      · exact .inl f
      · exact .inr (.inl f)
    linarith
  have z : ind (RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ∨
      RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n) = 0 := by
    unfold ind
    rw [if_neg (fun h => h.elim ra rs)]
  have r0 : ind (InactiveVerify ω a s ∨ UpperFail ω a s) ≤ ind (R ω a s) := by
    unfold ind
    by_cases e : InactiveVerify ω a s ∨ UpperFail ω a s
    · rw [if_pos e, if_pos (.inr (.inr e))]
    · rw [if_neg e]
      split <;> norm_num
  rw [z] at i
  linarith

#print axioms pay_cases_keep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
