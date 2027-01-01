import Uniform2752NonceGrantHide

/-! Compare only the tag-three words consumed by the ticket sets. See NonceCount2752.md. -/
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
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)

open Short2755.Primary.RootGame.Alias29.External.Projection (frame_msg)

def ordinaryHash (t : Member F T a D R) : Hash := extend D ∅ (MemberTab.tab t)

theorem memberDigest (messages : ∀ r m, msg r m ∈ D)
    (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1)
    (r : ZMod (2^92)) (m : Message) :
    (runTrial rows Q sites back inside z).h (msg r m) =
      ordinaryHash (indexAt rows Q sites back ⟨z.1,u⟩) (msg r m) := by
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let G := B.gate ω z.2.1 z.2.2
  have attach : Attached (compiled rows Q t).menu (rows t).seed (extend D ∅ (MemberTab.tab t))
      (key z.2.1 z.2.2) G :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps G D (runTrial rows Q sites back inside z).h := lastKeeps B ω z.2.1 z.2.2
  exact message_eq attach keep _ (messages r m) (msg_low m r)

theorem memberHide (messages : ∀ r m, msg r m ∈ D)
    (y z : carrier rows Q sites × Half × Half)
    (uy : (installedDraw rows Q sites back).usable y.1)
    (uz : (installedDraw rows Q sites back).usable z.1)
    (p : P) (same : ∀ q ∈ D, Away p q → (runTrial rows Q sites back inside y).h q =
      (runTrial rows Q sites back inside z).h q)
    (k : P → Fin 3) (A : ℕ → ℕ) :
    grantHide k A (ordinaryHash (indexAt rows Q sites back ⟨y.1,uy⟩)) =
    grantHide k A (ordinaryHash (indexAt rows Q sites back ⟨z.1,uz⟩)) := by
  apply grantHideEq
  intro r m
  have away : Away p (msg r m) := framedAway _ _ (by rw [frame_msg]; rfl)
  exact (memberDigest rows Q sites back inside messages y uy r m).symm.trans
    ((same _ (messages r m) away).trans (memberDigest rows Q sites back inside messages z uz r m))

#print axioms memberDigest
#print axioms memberHide
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
