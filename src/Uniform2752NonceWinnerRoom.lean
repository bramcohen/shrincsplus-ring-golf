import Uniform2752NonceWinnerMarked
import Uniform2752NonceReadoutRoom

/-! NonceWinnerRoom2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)



theorem winnerRoom [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (messages : ∀ r m, msg r m ∈ D)
    (room : Room (directRows (winnerOrdered input d f hb Q) hb) Q sites) :
    let W := winnerOrdered input d f hb Q
    let rs := directRows W hb
    ∃ b : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D,
      ∃ u : PoolReadout (installedDraw rs Q sites b) a sites (Replicas rs Q sites),
        Nonempty (∀ i j, Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Physical
          (installedDraw rs Q sites b) a installationSeed sites i j) ∧
        DirectAgreement W hb Q sites b inside u ∧
        (PriorRelease W hb Q sites b inside u → AtDraw rs Q sites b inside) := by
  intro W rs
  obtain ⟨b,⟨u⟩⟩ := (room_iff_readout rs Q sites).mp room
  haveI := tickets_pos T.p T.p_nn (leaves_one T rep)
  haveI := (plan (compiled rs Q) sites).hasSpare
  letI : Nonempty (Replicas rs Q sites) := by
    unfold Replicas
    infer_instance
  exact ⟨b,u,physicalOfReadout rs Q sites b u,
    winnerAgreement input d f hb Q sites b inside u messages,
    winnerDrawOfPrior input d f hb Q sites b inside u rep messages⟩

#print axioms winnerRoom
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
