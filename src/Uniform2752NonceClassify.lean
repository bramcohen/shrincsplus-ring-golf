import Uniform2752NoncePrefix

/-! Reduce the physical tests to off-place retention and non-seed events. -/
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
variable {D : Finset Query} {C : Type}

structure LocalFacts (v : Trial K) (place : M → P)
    (h : ∀ q, VisitWitness v D C (place q)) (md : MData V)
    (hid : History CappedWriter.size → V → Prop) (loc : Query → P) where
  point : ∀ q, (h q).old.P = v.P
  retain : ∀ q r, r ≠ place q → ∃ o : Observation (place q),
    ((h q).old.kept r → o.seen (h q).old.h 0) ∧ (o.seen v.h 0 → v.kept r)
  b : PanelData v
  panel : ∀ q u, u < (h q).stop → v.Agree u →
    ∀ m k es rel, Run v.p v.tree v.x u = ((Raw.sign m k,es),rel) → v.Prepared b es m rel
  obs : ∀ q, Observation (place q)
  source : ∀ q u, u < (h q).stop → v.Agree u → freshAt v u →
    (obs q).seen (h q).old.h u → (h q).old.E u
  target : ∀ q u, u < (h q).stop → v.Agree u → freshAt v u → v.E u →
    Marker.middlePlace v.p v.tree v.x md hid loc u ≠ some (place q) → (obs q).seen v.h u

def classified (place : M → P) (h : ∀ q, VisitWitness w D C (place q))
    (g : ∀ q, QuarterGate (h q) V) (inj : Function.Injective place)
    {md : MData V} {hid : History CappedWriter.size → V → Prop} {loc : Query → P}
    (room : ∀ q, (h q).stop < w.N)
    (first : ∀ q, ∃ j, (h q).stop ≤ j ∧ (h q).old.First j (place q))
    (d : LocalFacts w place h md hid loc) : PriorData w place h md hid loc where
  room := room
  first := first
  kept := by
    intro q
    obtain ⟨j,_,e⟩ := first q
    exact keptEarlier (h q) (d.point q) e (d.retain q)
  b := d.b
  panel := d.panel
  obs := d.obs
  oldEvent := fun q u lt ag fresh e => Or.inl (d.source q u lt ag fresh e)
  observe := by
    intro q u lt ag fresh event diff
    rcases event with e | seed
    · exact d.target q u lt ag fresh e diff
    · exact (noNewSeed (h q) lt (transferred place h g inj q u lt.le) ag seed).elim

#print axioms classified
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
