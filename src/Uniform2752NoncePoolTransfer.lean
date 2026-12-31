import Uniform2752NoncePoolScope

/-! Joint table and tape transfer from the actual readout. See ShellInstalled2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P (logWin)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open CappedGrid CappedGrid.Sampling
open Short2755.Windows (biasFactor)
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2754.Images (request)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

variable {Ω V E : Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [Nonempty E]
    {n : ℕ} {a : Adversary sub.sizes}

def PoolReadout.preparation {D : Finset Query} {B : Draw Ω Empty V n D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E) (Q : ℕ) :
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
  exchange _ _ := ⟨Equiv.refl Ω, fun _ => ⟨rfl,rfl⟩⟩
  path _ _ _ := le_rfl

theorem PoolReadout.scopeTransfer {Q : ℕ}
    {B : Draw Ω Empty V n (PopulationScope.domain a Q)}
    (u : PoolReadout B a (PopulationScope.sites a Q) E)
    (complete : sub.Completeness) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) :=
  (u.preparation Q).transfer (scope_log a (PopulationScope.extra a Q)) complete
    (scope_honest a (PopulationScope.extra a Q))

#print axioms PoolReadout.preparation
#print axioms PoolReadout.scopeTransfer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
