import ReaderMiddleGate2752

/-! The digest event on the actual list and its payment by `η` (R9, referee B4).

`StepsOff` at the **actual** list `xsA` and submitted reply `yA` gives the descent data.
`event_of_Steps` turns them into the digest event on that list.  The event is then paid
by `η` through MachineReader §5.1:
* `bytes` (Bytes): a submitted message already signed at this salt gives byte equality, which
  contradicts a counted win;
* `issueLog` (IssueLog §6.1): otherwise the digest event on the actual list, which is the list
  of first issues of distinct messages, gives a signal at the original core;
* `hη`: the core signal is part of `η`.

`signal_of_parts` proves `signal` from these, and `descentK_actual` proves `DescentK` at the
reader arguments (empty list, `OutputHit = η`) by `event_of_Steps` on `xsA` directly.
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





variable {sz : Sizes} {K : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

/-- The digest event on the actual list is paid by `η`. -/
theorem signal_of_parts (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (η Signed Core : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xsA : List _root_.Alias29.U2754.Digest.Answer)
    (yA : _root_.Alias29.U2754.Digest.Answer)
    (bytes : Keep → Signed → False)
    (issueLog : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      (∀ i ≤ n, real pg sk h p t i = Run p t x i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xsA yA → ¬ Signed → Core)
    (hη : Core → η) :
    Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      (∀ i ≤ n, real pg sk h p t i = Run p t x i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xsA yA → η :=
  fun kp ig ie ag ev => hη (issueLog kp ig ie ag ev (bytes kp))

/-- `DescentK` at the reader arguments, by `event_of_Steps` on the actual list. -/
theorem descentK_actual (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (I L η Signed Core : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xsA : List _root_.Alias29.U2754.Digest.Answer)
    (yA y : _root_.Alias29.U2754.Digest.Answer)
    (so : StepsOff pg sk h p t x (fun _ => 1) Keep InputEvent (IGen sk p t x n) False (I ∨ L)
      False η P xsA yA n)
    (bytes : Keep → Signed → False)
    (issueLog : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      (∀ i ≤ n, real pg sk h p t i = Run p t x i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xsA yA → ¬ Signed → Core)
    (hη : Core → η) :
    DescentK pg sk h p t x (fun _ => 1) Keep InputEvent (IGen sk p t x n) False (I ∨ L) False η
      P [] y n := by
  intro kp pos ig ie ag
  by_cases u : I ∨ L
  · exact .inr (.inl u)
  by_cases e : η
  · exact .inr (.inr (.inr (.inl e)))
  obtain ⟨S⟩ := so kp pos ig ie ag id u id e
  exact absurd (signal_of_parts pg sk h p t x n Keep InputEvent η Signed Core P xsA yA bytes
    issueLog hη kp ig ie ag
    (Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event_of_Steps P xsA yA S)) e

#print axioms signal_of_parts
#print axioms descentK_actual
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
