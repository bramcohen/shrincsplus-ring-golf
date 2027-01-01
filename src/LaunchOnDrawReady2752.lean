import Uniform2752NonceScope
import ReaderSupply2752
import Uniform2752NonceDraw

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

private theorem scope_launch {K : Type} (w : Trial K) {D : Finset Query} {H : Hash}
    (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) :
    ILaunch programs w.sk H w.p w.tree w.x w.N w.E w.Active w.Fits ↔
    ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits := by
  unfold ILaunch
  refine exists_congr fun i => ?_
  rw [(scopeWalk w agree sub i).1]

theorem _root_.Ready2752.LaunchOnDraw.checked
  {K : Type} (w : Trial K) {D : Finset Query} {Ω V : Type} {N : ℕ}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (a s : Half)
    (onGrid : OnDraw w B ω a s)
    (launch : ILaunch programs (key a s) (B.oracle ω a s)
      (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) N
      (gridIEP B.layer B.suffix B.tree B.labels B.gate ω a s)
      w.Active w.Fits) : w.I := by
  have agree : ∀ q ∈ D, B.oracle ω a s q = w.h q := by
    intro q mem
    rw [onGrid.hash, Draw.lastTable, dif_pos ω.property]
    simp only [extend, dif_pos mem]
    rfl
  rw [← onGrid.seed, ← onGrid.service, ← onGrid.tree, ← onGrid.labels,
    ← onGrid.size, ← onGrid.event] at launch
  exact w.hIL ((scope_launch w agree onGrid.domain).mp launch)

#print axioms _root_.Ready2752.LaunchOnDraw.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
