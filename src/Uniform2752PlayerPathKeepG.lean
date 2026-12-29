import Uniform2752PlayerPathKeep

/-! The guarded Descent input (PlayerDescent2752.md, PlayerExceptions2752.md).

* `agree_all`: off a genuine list hit, `RAsk` and `RSign`, the real and serviced walks agree at
  every prefix through `n`.
* `DescentK` is `Descent` used only on a kept installation with a counted real win, no genuine
  list hit, no earlier input event and full prefix agreement.
* `pay_cases_keep_g` is `pay_cases_keep` with `DescentK` in place of `Descent`.  The bound is
  unchanged.
* `event_nil`: the digest event on the empty list is false, so with `xs = []` off the guard,
  `ind B` is the output-hit indicator there.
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



variable {sz : Sizes} {K : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

theorem big_of_diff (n : ℕ) {i : ℕ} (hi : i < n) (ei : real pg sk h p t i = Run p t x i)
    (di : Diff pg sk h p t x (Run p t x i)) :
    (RAsk pg sk h p t x n ∨ RSign pg sk h p t x n) ∨ IGen sk p t x n := by
  have ei0 := ei
  have di0 := di
  rcases hz : Run p t x i with ⟨⟨s, es⟩, rel⟩
  rw [hz] at ei di
  cases s with
  | done a => exact absurd di (diff_done pg sk h p t x)
  | ask q k =>
    have c := diff_ask pg sk h p t x ei di
    by_cases g : Gen sk q
    · exact .inr (gen_list sk p t x hi hz c g)
    · exact .inl (.inl ⟨i, hi, ei0, di0, q, k, es, rel, hz, g⟩)
  | sign m k => exact .inl (.inr ⟨i, hi, ei0, di0, m, k, es, rel, hz⟩)

/-- With no genuine list hit and no first difference, the two walks agree at every prefix. -/
theorem agree_all (n : ℕ) (ig : ¬ IGen sk p t x n) (ra : ¬ RAsk pg sk h p t x n)
    (rs : ¬ RSign pg sk h p t x n) : ∀ i ≤ n, real pg sk h p t i = Run p t x i := by
  intro i hi
  rcases first_diff pg sk h p t x i with e | ⟨j, hj, ej, dj⟩
  · exact e
  · rcases big_of_diff pg sk h p t x n (by omega) ej dj with (r | r) | r
    · exact absurd r ra
    · exact absurd r rs
    · exact absurd r ig

/-- **Named input**, guarded (Uniform2754WorkerThreeDeepRead.md §6, PlayerDescent2752.md and
PlayerExceptions2752.md).  On a kept installation with a counted real win, no genuine list hit,
no earlier input event, and agreement of the two walks at every prefix through `n`, a win is
at an inactive verification place, fails the upper identification, fires an input or output
test, or gives the digest event. -/
def DescentK (w : RunState sz (K × Coord) → ℚ) (Keep : Prop) (InputEvent : ℕ → Prop)
    (IGenP InactiveVerify UpperFail InputEv OutputHit : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xs : List _root_.Alias29.U2754.Digest.Answer)
    (y : _root_.Alias29.U2754.Digest.Answer) (n : ℕ) : Prop :=
  Keep → 0 < w (real pg sk h p t n) → ¬ IGenP → (¬ ∃ j < n, InputEvent j) →
    (∀ i ≤ n, real pg sk h p t i = Run p t x i) →
    InactiveVerify ∨ UpperFail ∨ InputEv ∨ OutputHit ∨
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xs y

/-- The digest event on the empty list is false: nothing is gathered. -/
theorem event_nil (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer) :
    ¬ Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P [] y := by
  intro e
  obtain ⟨_, ⟨⟨i, hi⟩, _⟩, _⟩ := e
  obtain ⟨z, hz, _⟩ := hi
  exact absurd hz (List.not_mem_nil)

theorem pay_cases_keep_g {Ω : Type} [Fintype Ω] (n : ℕ) (pg : Ω → Programs sz)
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
    (descent : ∀ ω a s, DescentK (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) w (Keep ω a s)
      (InputEvent ω a s) (IGen (key a s) (pp ω) (tt ω) (xx ω) n) (InactiveVerify ω a s)
      (UpperFail ω a s) (InputEv ω a s) (OutputHit ω a s) (P ω a s) (xs ω a s) (y ω a s) n) :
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
  by_cases ig : IGen (key a s) (pp ω) (tt ω) (xx ω) n
  · have g1 : ind (IGen (key a s) (pp ω) (tt ω) (xx ω) n) = 1 := ind_one ig
    rw [hI] at g1
    have := w1 (Run (pp ω) (tt ω) (xx ω) n)
    linarith
  have ag := agree_all (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ig ra rs
  have dK := descent ω a s kp pos ig ie ag
  have v := svc_of_descent (pp ω) (tt ω) (xx ω) w w1 _ _ _ _ _ _ _ n
    (fun _ => dK) (U ω a s) hU (ind_nn _)
  linarith


#print axioms agree_all
#print axioms event_nil
#print axioms pay_cases_keep_g
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
