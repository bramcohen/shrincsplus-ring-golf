import Uniform2752FinalPExtMeterRates
import Uniform2754TransportBottomDriverOuterMeterPosted
import Uniform2754TransportBottomDriverRecoveredStates

/-!
Statement and proofs; built by the lead before landing.

Statement first. Corrected twin of Uniform2752FinalPExtMeterBase (namespace `ExtMeterB`, same definitions `StepChoice`, `ExtPolicy`, `stepState`, `traceChoices`, `finalPayExt`, `pathAvgExt`, `revisedExt`, `rewardExt`,
theorem `active_eq_ext`), with one change: `idle_frame` now says the rate is `⟨1, 0, 0⟩` (the step uses its own tick, nothing is saved) instead of `⟨0, 0, 0⟩`.
Reason: in `stepState` the saved ticks go `e ↦ e + 1 - rate.k`. A digest step (hash query answered by the frame, or a sign step) is paid by the move `digest_move` from reserve index `n` to `n + 1`, so it cannot also save its tick.
With rate `⟨0,0,0⟩` it saves one, and the bound at index `n + e` cannot be proved by induction at such a step (the tail bound has the same index as the target, while `digest_move` needs one more). It is also false in general:
two digest steps then one `ratePk3` step (budget `3 <= e + 1`) pay about `2 * price + 5 / 2^128`, while `reserve price 3` is about `3 * price` and `price` may be as small as `Alt131.c = 1.95 / 2^128`.
Rate `⟨1,0,0⟩` is row 0 of `actionTable2752` (valid). Rows that save a tick (`⟨0,0,0⟩`, row 11) remain allowed on the non-digest steps (`frame q = none`), where the step uses the fresh move.
Adapted from Uniform2752FinalPExtMeterBase (landed); the only change is the rate in `idle_frame` and the namespace.
Status of the inputs: none; all fields of `ExtPolicy` are hypotheses on a policy. Joint satisfiability: the policy with rate `⟨1,0,0⟩` at every `some` snapshot and `⟨0,0,0⟩` at `none`, no marks, memory unchanged, satisfies every field (row 0 is valid, `1 <= e + 1`).
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate)
open ShrincsGolf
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
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable {sz : Sizes} {K Mem : Type} {n : ℕ}

structure StepChoice (Mem : Type) where
  rate : ActionRate
  mark : Answer → Prop
  next : Answer → Mem

structure ExtPolicy (sz : Sizes) (K Mem : Type) where
  x : K × Coord → Label
  initMem : Mem
  choose : Mem → ℕ → Snapshot sz K → StepChoice Mem
  valid : ∀ m e s, (choose m e s).rate.Valid
  budget : ∀ m e s, (choose m e s).rate.k ≤ e + 1
  idle_none : ∀ m e, (choose m e none).rate = ⟨0, 0, 0⟩ ∧
    (∀ z, ¬(choose m e none).mark z) ∧ (∀ z, (choose m e none).next z = m)
  idle_frame : ∀ m e pg es rel,
    (match pg with | .ask q _ => (frame q).isSome | _ => true) = true →
    (choose m e (some ((pg, es), rel))).rate = ⟨1, 0, 0⟩ ∧
    (∀ z, ¬(choose m e (some ((pg, es), rel))).mark z) ∧
    (∀ z, (choose m e (some ((pg, es), rel))).next z = m)
  incidence : ∀ m e s,
    avg singleDraw (fun z => ENNReal.ofReal (flag ((choose m e s).mark z) : ℝ)) ≤
      ENNReal.ofReal ((choose m e s).rate.hit : ℝ)

def stepState (P : ExtPolicy sz K Mem) {n : ℕ} (d : Tape n) (snaps : Fin n → Snapshot sz K)
    (m₀ : Mem) (e₀ : ℕ) : ℕ → Mem × ℕ
  | 0 => (m₀, e₀)
  | i+1 =>
    if h : i < n then
      ((P.choose (stepState P d snaps m₀ e₀ i).1 (stepState P d snaps m₀ e₀ i).2 (snaps ⟨i, h⟩)).next (d ⟨i, h⟩),
        (stepState P d snaps m₀ e₀ i).2 + 1 -
          (P.choose (stepState P d snaps m₀ e₀ i).1 (stepState P d snaps m₀ e₀ i).2 (snaps ⟨i, h⟩)).rate.k)
    else stepState P d snaps m₀ e₀ i

def traceChoices (P : ExtPolicy sz K Mem) (n : ℕ) (d : Tape n) (snaps : Fin n → Snapshot sz K)
    (m₀ : Mem) (e₀ : ℕ) : Fin n → StepChoice Mem :=
  fun i => P.choose (stepState P d snaps m₀ e₀ i.val).1 (stepState P d snaps m₀ e₀ i.val).2 (snaps i)

def finalPayExt (P : ExtPolicy sz K Mem) {n : ℕ} (d : Tape n)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (m₀ : Mem) (e₀ : ℕ) (past : Prop) (y : State) (l : States sz K) : ℝ≥0∞ :=
  (∑ i : Fin n, ENNReal.ofReal ((traceChoices P n d (fun j => l[j.val]?) m₀ e₀ i).rate.fee : ℝ)) +
  (if (past ∨ ∃ i, (traceChoices P n d (fun j => l[j.val]?) m₀ e₀ i).mark (d i)) ∨
      seenMain game.covered C y then 1 else 0)

def pathAvgExt (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer) {n : ℕ} (L : ℕ)
    (es : History sz) (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ)
    (init : State) (past : Prop) (V : Tape n → Channel sz (K × Coord)) : ℝ≥0∞ :=
  avg (fair n) (fun t => path (config game) (V t) P.x frame pg es rel n L init
    (finalPayExt P t game C m₀ e₀ past))

def revisedExt (P : ExtPolicy sz K Mem) (pg : Raw sz Bool) (c : Channel sz (K × Coord)) (f : CoreState)
    (n : ℕ) :=
  states P.x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) pg n

def rewardExt (P : ExtPolicy sz K Mem) (pg : Raw sz Bool) {n : ℕ} (d : Tape n)
    (c : Channel sz (K × Coord)) : Reader.Reward Message _root_.Alias29.Digest.Answer where
  hit f := ∃ i, (traceChoices P n d (revisedExt P pg c f n) P.initMem 0 i).mark (d i)
  fee f := ∑ i : Fin n, ENNReal.ofReal
    ((traceChoices P n d (revisedExt P pg c f n) P.initMem 0 i).rate.fee : ℝ)

theorem active_eq_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool) {n : ℕ} (d : Tape n)
    (c : Channel sz (K × Coord)) (game : Game _root_.Alias29.Digest.Answer) (L : ℕ)
    (b e : List _root_.Alias29.Digest.Answer) (safe : pg.Safe L) (y : State) :
    let l := c.prefixOf P.x frame (fun z => digestAt y.core z.1 z.2) (signedAt y.core)
      n pg [] (fun _ => false) L
    finalPayExt P d game (b ++ e) P.initMem 0 False y l =
      Stopped.Reader.active game (rewardExt P pg d c) b e y := by
  intro l
  have eq (i : Fin n) : l[i.val]? = revisedExt P pg c y.core n i := by
    unfold l
    rw [public_prefix]
    exact (states_eq _ _ _ _ _ safe i).symm
  have fe : (fun j : Fin n => l[j.val]?) = revisedExt P pg c y.core n := funext eq
  unfold finalPayExt Stopped.Reader.active
  rw [fe]
  simp only [false_or]
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · have h : ((∃ i, (traceChoices P n d (revisedExt P pg c y.core n) P.initMem 0 i).mark (d i)) ∨
        seenMain game.covered (b ++ e) y) ↔
        (seenMain game.covered (b ++ e) y ∨ (rewardExt P pg d c).hit { y.core with otherBad := false }) :=
      or_comm
    exact if_congr h rfl rfl
  rfl

#print axioms active_eq_ext
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
