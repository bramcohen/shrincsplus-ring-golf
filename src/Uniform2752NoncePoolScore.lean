import Uniform2752NoncePoolScope

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open CappedWriter (size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2752
open _root_.Alias29.U2754.Images (request)
open Short2755.Windows (biasFactor)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {Ω V E : Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [Nonempty E]
    {n : ℕ} {a : Adversary size}
    {D : Finset Query} {B : Draw Ω Empty V n D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}

def PoolReadout.preparation (u : PoolReadout B a sites E) (Q : ℕ) :
    Preparation a Q D installationSeed sites (B.score a Q) where
  source := B.lastTable
  target := B.lastTable
  coin := B.coins
  mixture := by
    intro i j f
    refine Eq.trans ?_ (source_mean a D E installationSeed sites (key i j) f)
    refine Fintype.expect_equiv (u.pool i j) _ _ ?_
    intro w
    rw [u.last w i j]
    exact congrArg (f _) (u.coins w i j)
  exchange := fun _ _ => ⟨Equiv.refl Ω, fun _ => ⟨rfl, rfl⟩⟩
  path _ _ _ := le_rfl

theorem PoolReadout.scoreBound {extra : Finset Query}
    {G : Draw Ω Empty V n (scope a extra)}
    (u : PoolReadout G a (scope_request a extra) E) (Q : ℕ)
    (complete : SignerLog.sub.Completeness) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (G.score a Q)) :=
  (u.preparation Q).transfer (scope_log a extra) complete (scope_honest a extra)

#print axioms PoolReadout.preparation
#print axioms PoolReadout.scoreBound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
