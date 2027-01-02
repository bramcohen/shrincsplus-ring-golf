import Uniform2752NonceScope
import SignLogInstalledGridDraw2752

/-! Actual usable grid coupling on the finite trial. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Alias29.Contest (extend)
variable {Ω : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (i j : Half)

theorem restrictCoupled {H : Hash} (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D)
    (full : Coupled programs w.sk H w.p w.tree w.x w.E w.N) :
    Coupled programs w.sk w.h w.p w.tree w.x w.E w.N := by
  intro u lt ag q k es rel atU miss ng off
  obtain ⟨eq,covered⟩ := scopeWalk w agree sub u
  rw [ag,atU] at covered
  have mem : q ∈ D := covered (Finset.mem_insert_self ..)
  rw [← agree q mem]
  exact full u lt (eq.trans ag) q k es rel atU miss ng off

structure OnDraw (w : Trial K) (B : Draw Ω K V N D) (ω : {o // B.usable o}) (i j : Half) : Prop where
  size : w.N = N
  seed : w.sk = key i j
  hash : w.h = extend D ∅ (B.lastTable ω.val i j)
  service : w.p = gridServiceP B.layer B.suffix ω
  tree : w.tree = B.tree ω
  labels : w.x = B.labels ω
  event : w.E = gridIEP B.layer B.suffix B.tree B.labels B.gate ω i j
  domain : rawScope w.sk w.tree ⊆ D

theorem drawCoupled (onGrid : OnDraw w B ω i j) :
    Coupled programs w.sk w.h w.p w.tree w.x w.E w.N := by
  apply restrictCoupled w (H := B.oracle ω i j) _ onGrid.domain
  · rw [onGrid.seed,onGrid.service,onGrid.tree,onGrid.labels,onGrid.event,onGrid.size]
    exact coupled_gridP B.layer B.suffix B.tree B.labels B.gate programs B.hd B.hk ω i j
  · intro q mem
    rw [onGrid.hash,Draw.lastTable,dif_pos ω.property]
    simp only [extend,dif_pos mem]
    rfl

#print axioms restrictCoupled
#print axioms drawCoupled
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
