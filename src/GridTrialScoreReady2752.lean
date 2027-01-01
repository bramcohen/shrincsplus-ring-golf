import ReaderInstalledTrial2752

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

variable {Ω V : Type} {D : Finset Query} (a : Adversary size) (Q : ℕ)
    (B : Draw Ω Empty V (Q-6) D)
    (inside : trialSites a Q ⊆ D)
    (pk : Ω × Half × Half → PublicKey)
    (kept : {o // B.usable o} → P → Prop)

theorem _root_.Ready2752.GridTrialScore.checked
  (z : Ω × Half × Half) :
    (trial a Q B inside pk kept z).X = B.score a Q z.1 z.2.1 z.2.2 := by
  have htab : (fun q : D => extend D ∅ (B.lastTable z.1 z.2.1 z.2.2) q.val) =
      B.lastTable z.1 z.2.1 z.2.2 := by
    funext q
    simp only [extend, dif_pos q.property]
  have hafter : Uniform2754.Compiler.after programs (key z.2.1 z.2.2) a =
      Short2755.Primary.RootGame.Alias29.External.InstallGame.after
        (_root_.Alias29.Contest.machinePrograms sub) a (key z.2.1 z.2.2) := by
    unfold Uniform2754.Compiler.after Short2755.Primary.RootGame.Alias29.External.InstallGame.after
    unfold CappedWriter.programs
    apply congrArg (Bind.bind _)
    funext x
    cases x with
    | none => rfl
    | some pk' =>
      apply congrArg (Bind.bind _)
      funext y
      rcases y with ⟨_ | forgery, log⟩ <;> rfl
  have hkeep : (trial a Q B inside pk kept z).Keep ↔ B.keep a Q z.1 z.2.1 z.2.2 := by
    unfold Trial.Keep Draw.keep counted
      Short2755.Primary.RootGame.Alias29.External.InstallGame.wins
    dsimp only [trial]
    rw [htab, hafter]
  rw [Trial.X, Draw.score_eq, propext hkeep]

#print axioms _root_.Ready2752.GridTrialScore.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
