import Uniform2752NoncePoolScope

/-! Keep the two permutations, not just their marginal law. See NonceCount2752.md. -/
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

structure PoolReadout {Ω V : Type} {n : ℕ} {D : Finset Query} (B : Draw Ω Empty V n D)
    (a : Adversary size) (sites : ∀ sk b, request (installationSeed sk) b ∈ D) (E : Type) where
  pool : Half → Half → Ω ≃ Pool a D E
  last : ∀ w i j, B.lastTable w i j =
    install (installationSeed (key i j)) D (sites (key i j))
      (pool i j w).1.1 (pool i j w).2.1
  coins : ∀ w i j, B.coins w = privateTape a D E (pool i j w)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


abbrev Replicas := Tickets T.p × R × Tables D × Tp (Q-6) × (plan (compiled rows Q) sites).spare

def Room : Prop := (plan (compiled rows Q) sites).room (coinAt T a D R)
  (originalAt T a D R installationSeed sites) (Q-6)

theorem poolReadout (room : Room rows Q sites) :
    ∃ b : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D,
      Nonempty (PoolReadout (installedDraw rows Q sites b) a sites (Replicas rows Q sites)) := by
  let G := plan (compiled rows Q) sites
  let n := Q-6
  let orig := originalAt T a D R installationSeed sites
  have matchAt (i j : Half) := fillFallback (active (D := D) (N := n) (eligible F T a D R))
    (fun w => coinAt T a D R w.1) (G.placed i j)
    (fun w => orig w.1 i j) (room i j)
  choose π hπ using matchAt
  let b := fun w i j => orig (π i j w).1 i j
  let B := G.expanded n b
  have exchanged (i j : Half) := B.free i j (G.fibres n b i j)
  choose ρ hρ using exchanged
  refine ⟨b,⟨⟨fun i j => (ρ i j).trans (G.poolIndex n (π i j)),?_,?_⟩⟩⟩
  · intro w i j
    change B.lastTable w i j = orig (π i j (G.flatten n (ρ i j w)).1).1 i j
    rw [← (hρ i j w).1]
    change (G.expanded n b).before _ _ _ = _
    rw [G.before_eq]
    unfold Draw.before
    split
    · rename_i h
      exact ((hπ i j).2 ⟨(G.flatten n (ρ i j w)).1,h⟩).symm
    · rfl
  · intro w i j
    exact (hρ i j w).2.symm.trans ((hπ i j).1 (G.flatten n (ρ i j w)).1).symm

#print axioms poolReadout
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
