import Uniform2752NoncePoolScope

/-! NonceWinnerRoom2752. -/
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


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]



variable {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw rows Q sites back) a sites E)

include u in
theorem beforePool (i j : Half) :
    let B := installedDraw rows Q sites back
    ∃ e : carrier rows Q sites ≃ Pool a D E, ∀ w,
      B.before w i j = Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.source a D E installationSeed sites (key i j) (e w) ∧
      B.coins w = privateTape a D E (e w) := by
  intro B
  let G := plan (compiled rows Q) sites
  obtain ⟨ρ,hρ⟩ := B.free i j (G.fibres (Q-6) back i j)
  refine ⟨ρ.symm.trans (u.pool i j),fun w => ?_⟩
  have h := hρ (ρ.symm w)
  rw [ρ.apply_symm_apply] at h
  exact ⟨h.1.trans (u.last _ i j),h.2.trans (u.coins _ i j)⟩

include u in
theorem physicalOfReadout [Nonempty E] :
    Nonempty (∀ i j, Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Physical
      (installedDraw rows Q sites back) a installationSeed sites i j) := by
  have h (i j : Half) := beforePool rows Q sites back u i j
  choose e he using h
  exact ⟨fun i j => physicalOfPool _ a installationSeed sites i j (e i j)
    (fun w => (he i j w).1) (fun w => (he i j w).2)⟩

#print axioms beforePool
#print axioms physicalOfReadout
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
