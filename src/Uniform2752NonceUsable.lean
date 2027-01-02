import Uniform2752NonceRunGrid

/-! Old trials of marked places are usable. See NonceRun2752.md. -/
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
variable {C : Type} {v : Trial K} {p : P}
    (trial : Ω × Half × Half → Trial K)

theorem sourceUsable
    (off : ∀ y : Ω × Half × Half, ¬ B.usable y.1 → ∀ u, (trial y).E u)
    (a : VisitWitness v D C p) {y : Ω × Half × Half} (old : a.old = trial y) :
    B.usable y.1 := by
  by_contra absent
  have event := off y absent a.stop
  rw [← old] at event
  exact a.clear.2.2 ⟨a.stop,a.time,event⟩

#print axioms sourceUsable
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
