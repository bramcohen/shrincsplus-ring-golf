import Uniform2752FinalPExtMeterRates
import Uniform2754TransportBottomDriverOuterMeterPosted
import Uniform2754TransportBottomDriverRecoveredStates

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M2 of the comparison build plan (A38), lane IA: the causal, memory- and token-carrying extension of the landed flat meter (`Meter.Gauge`, `finalPay`, `pathAvg`, `reward`, `active_eq`
of Uniform2754TransportBottomDriverOuterMeterBase / Posted). `StepChoice Mem` (a rate, the marked answers, the next memory), `ExtPolicy sz K Mem` (the label map `x`, the initial memory `initMem`, the choice
`choose m e s` from the memory `m`, the saved tokens `e` and the snapshot `s`, with fields `valid`, `budget : rate.k <= e + 1`, `idle_none`, `idle_frame` (zero rate, nothing marked, memory unchanged when the snapshot is
`none` or its query is answered by the frame or is a sign/done step), `incidence`), the definitions `stepState` (memory and saved tokens after `i` steps: `(next (d i), e + 1 - rate.k)`), `traceChoices`, `finalPayExt`,
`pathAvgExt`, `rewardExt`, and the theorem `active_eq_ext`: `finalPayExt P d game (b ++ e) P.initMem 0 False y l = Stopped.Reader.active game (rewardExt P pg d c) b e y` for `l` the live prefix states.
Adapted from the signatures of A38 M2 and from `Meter.finalPay`, `Meter.pathAvg`, `Meter.reward`, `Meter.active_eq` (the proof of `active_eq_ext` is that of `Meter.active_eq`: `public_prefix` and `states_eq`, then the
two summands); changes against the proposal: (1) the proposal left `traceChoices`, `finalPayExt`, `pathAvgExt`, `rewardExt` without bodies; they are defined here by `stepState`; (2) `digestAt` and `signedAt` are
`Channel.digestAt` and `Channel.signedAt` (opened as in `Meter.active_eq`), not `Projection.digestAt`; (3) `Answer` is `Uniform2754.Menu.Answer` for the tape and `_root_.Alias29.Digest.Answer` for the game, as in the landed meter.
The flat meter is the case `Mem := Unit`, `rate := (1, unitFee s, Menu.m)`-style (not stated here). Not in this module: the front/expose step lemmas and the bound (later modules).
Status of the inputs: none; all fields of `ExtPolicy` are hypotheses on a policy, to be instantiated later. Joint satisfiability: the policy with `choose := fun m _ _ => ⟨⟨0,0,0⟩, fun _ => False, fun _ => m⟩` satisfies every field.
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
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
    (choose m e (some ((pg, es), rel))).rate = ⟨0, 0, 0⟩ ∧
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
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
