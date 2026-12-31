import Uniform2752NonceDirectCache
import ReaderVerifierRelease2752

/-! Fixed verifier inputs for both population grid obligations.
See ShellNonce2752 section 5.8 and ReaderDirectRelease2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (event)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (extend footprint)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R]
    (Q : ℕ) (d : DirectData (Member F T a (domain a Q) R))
    (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))

/-- The release hypotheses concern the actual full destination and the
history reached at the same triple. The event is tested only in the conclusion. -/
theorem directRelease :
    let rs := directRows d (bank a Q)
    let B := installedDraw rs Q (sites a Q) b
    let tr := runTrial rs Q (sites a Q) b (trials a Q)
    let p := gridServiceP B.layer B.suffix
    let bad := gridIEP B.layer B.suffix B.tree B.labels B.gate
    ∀ (L η : carrier rs Q (sites a Q) → Half → Half → Prop)
      (xsA : {o // B.usable o} → Half → Half → List Answer)
      (yA : {o // B.usable o} → Half → Half → Answer),
    (∀ (ω : {o // B.usable o}) (i j : Half), (tr (ω.val,i,j)).I ∨ L ω.val i j → xsA ω i j = []) →
    (∀ (ω : {o // B.usable o}) (i j : Half),
      let h := B.oracle ω i j
      B.keep a Q ω.val i j →
      ¬ IGen (key i j) (p ω) (B.tree ω) (B.labels ω) (Q-6) →
      (¬ ∃ n < Q-6, bad ω i j n) →
      (∀ n ≤ Q-6, real programs (key i j) h (p ω) (B.tree ω) n =
        Run (p ω) (B.tree ω) (B.labels ω) n) →
      ¬ ((tr (ω.val,i,j)).I ∨ L ω.val i j) → ¬ η ω.val i j →
      let es := (Run (p ω) (B.tree ω) (B.labels ω) (Q-6)).1.2
      ∃ m pk (v : Decoded h m) need log g r tab,
        VerifierRelease.Machine programs (key i j) h m pk v es need log ∧
        Nonempty (VerifierRelease.Installed programs (key i j) h m v es need point2752
          (xsA ω i j) (yA ω i j) (η ω.val i j) g r tab)) →
    (∀ (ω : {o // B.usable o}) (i j : Half), StepsOff programs (key i j) (B.oracle ω i j) (p ω) (B.tree ω) (B.labels ω)
      (fun _ => 1) (B.keep a Q ω.val i j) (bad ω i j)
      (IGen (key i j) (p ω) (B.tree ω) (B.labels ω) (Q-6)) False
      ((tr (ω.val,i,j)).I ∨ L ω.val i j) False (η ω.val i j) point2752
      (xsA ω i j) (yA ω i j) (Q-6)) ∧
    (∀ (ω : {o // B.usable o}) (i j : Half), B.keep a Q ω.val i j →
      ¬ IGen (key i j) (p ω) (B.tree ω) (B.labels ω) (Q-6) →
      (¬ ∃ n < Q-6, bad ω i j n) →
      (∀ n ≤ Q-6, real programs (key i j) (B.oracle ω i j) (p ω) (B.tree ω) n =
        Run (p ω) (B.tree ω) (B.labels ω) n) →
      event point2752 (xsA ω i j) (yA ω i j) → η ω.val i j) := by
  intro rs B tr p bad L η xsA yA off supply
  have pair := fun (ω : {o // B.usable o}) (i j : Half) =>
    VerifierRelease.release_pair programs (key i j) (B.oracle ω i j)
      (p ω) (B.tree ω) (B.labels ω) (Q-6) (B.keep a Q ω.val i j)
      (IGen (key i j) (p ω) (B.tree ω) (B.labels ω) (Q-6))
      ((tr (ω.val,i,j)).I ∨ L ω.val i j) (η ω.val i j) (bad ω i j) point2752
      (xsA ω i j) (yA ω i j) (off ω i j) (supply ω i j)
  exact ⟨fun ω i j => (pair ω i j).1, fun ω i j => (pair ω i j).2⟩

#print axioms directRelease
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
