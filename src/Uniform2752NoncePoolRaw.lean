import Uniform2752NoncePoolIndex

/-! The same selected coefficient table survives completion and exchange. See NonceCount2752.md. -/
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

namespace PoolReadout
variable {Ω V E : Type} {n : ℕ} {D : Finset Query} {B : Draw Ω Empty V n D}
    {a : Adversary size} {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E)

theorem selectedRaw (z : Ω × Half × Half) :
    gather (lastTableAt B z ∘ select (installationSeed (key z.2.1 z.2.2)) D
      (sites (key z.2.1 z.2.2))) = raw (u.index z).1 := by
  rw [lastTableAt,u.last]
  exact read_installed _ _ _ _ _
#print axioms selectedRaw
end PoolReadout

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


theorem installedRaw (ω : {w // (installedDraw rows Q sites back).usable w}) (i j : Half) :
    gather ((installedDraw rows Q sites back).lastTable ω.val i j ∘
      select (installationSeed (key i j)) D (sites (key i j))) =
        (indexAt rows Q sites back ω).val.2.1.1 := by
  let B := installedDraw rows Q sites back
  let G := plan (compiled rows Q) sites
  let t := (G.link (Q-6)).symm ω
  let A := Installed.source (prepare (compiled rows Q))
  let g := G.gate t.1 i j
  let z := (swapCells t.2.1 (G.decode i j t.1 t.2.2.1).2).2
  have raw := (A.recordAt t.1).installed_raw D (key i j) (sites (key i j))
    t.1.val.2.1.1 (A.seedAt t.1) (A.saltAt t.1)
  refine Eq.trans (congrArg gather ?_) raw
  funext b
  let q := request (installationSeed (key i j)) b
  have mem : q ∈ D := sites (key i j) b
  have gen : Gen (key i j) q := request_gen _ _ b (installationSeed_ok _)
  have off : q ∉ freeP (B.gate ω i j).fams (B.gate ω i j).Δ (B.gate ω i j).sk := by
    intro h
    apply (mem_filter.mp h).2
    rw [B.hk]
    exact gen
  have kept := lastKeeps B ω i j q mem off
  simp only [extend,dif_pos mem] at kept
  have gg : Gen g.sk q := by
    change Gen (G.gate t.1 i j).sk q
    rw [G.hk]
    exact gen
  exact kept.trans (fullGate_genuine g z gg)

theorem memberRaw {E : Type}
    (u : PoolReadout (installedDraw rows Q sites back) a sites E)
    (z : carrier rows Q sites × Half × Half) (ok : (installedDraw rows Q sites back).usable z.1) :
    (indexAt rows Q sites back ⟨z.1,ok⟩).val.2.1.1 = PoolReadout.raw (u.index z).1 :=
  (installedRaw rows Q sites back ⟨z.1,ok⟩ z.2.1 z.2.2).symm.trans (u.selectedRaw z)

#print axioms installedRaw
#print axioms memberRaw
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
