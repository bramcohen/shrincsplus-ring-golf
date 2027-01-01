import Uniform2752NonceClassify
import Uniform2752NonceDraw

/-! Input tests depend only on the public ask and the indicated fields. See NonceRun2752.md. -/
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
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open Uniform2754.Calls.Wire (Ring)
variable {p : P} {loc : Query → P} {u : ℕ}

structure GateView (K V : Type) where
  Δ : Deep CappedWriter.size K
  Q : QData
  release : History CappedWriter.size → Loc → Bool
  md : MData V
  hid : History CappedWriter.size → V → Prop
  up : UData CappedWriter.size

def viewOf (G : ReaderGateP CappedWriter.size K V) : GateView K V :=
  ⟨G.Δ,G.Q,G.zavail,G.M,G.hid,G.U⟩

def GateView.hit (d : GateView K V) (loc : Query → P) (p : P)
    (q : Query) (es : History CappedWriter.size) : Prop :=
  (∃ c μ, deepAt d.Δ q = some c ∧ miss d.Δ es c = some (μ,d.Δ.U μ)) ∨
  (∃ r, d.Q.decode q = some r ∧ d.Q.Hit d.release es r) ∨
  (q ∈ d.up.cells ∧ d.up.Hit es q) ∨
  (loc q ≠ p ∧ ∃ r, d.md.decode q = some r ∧ d.md.Hit d.hid es r)

def GateView.seen (d : GateView K V) (loc : Query → P) (p : P)
    (w : Trial K) (u : ℕ) : Prop :=
  ∃ q es, Ask w.p w.tree w.x u q es ∧ cached q es = none ∧ d.hit loc p q es

variable {D : Finset Query} {C : Type} {v : Trial K} {a : VisitWitness v D C p}

theorem QuarterGate.eventOfSeen (g : QuarterGate a V)
    (seen : (viewOf g.G).seen loc p a.old u) : a.old.E u := by
  obtain ⟨q,es,⟨k,rel,run⟩,fresh,hit⟩ := seen
  rw [g.service] at run
  rw [g.event]
  rcases hit with ⟨c,μ,dc,missed⟩ | ⟨r,dc,test⟩ | ⟨mem,test⟩ | ⟨_,r,dc,test⟩
  · exact .inl ⟨q,k,es,rel,c,μ,run,fresh,dc,missed⟩
  · have pick := gateAt_of_decode g.G.fams g.apart (k := 0) (c := r) (q := q) dc
    exact .inr ⟨q,k,es,rel,⟨0,r⟩,run,fresh,pick,test⟩
  · have dc : (g.G.fams 3).decode q = some ⟨q,mem⟩ := by
      change (@dite _ (q ∈ g.G.U.cells) (Classical.propDecidable _)
        (fun h => some ⟨q,h⟩) (fun _ => none)) = some ⟨q,mem⟩
      exact dif_pos mem
    have pick := gateAt_of_decode g.G.fams g.apart (k := 3) (c := ⟨q,mem⟩) (q := q) dc
    exact .inr ⟨q,k,es,rel,⟨3,⟨q,mem⟩⟩,run,fresh,pick,test⟩
  · have pick := gateAt_of_decode g.G.fams g.apart (k := 1) (c := r) (q := q) dc
    exact .inr ⟨q,k,es,rel,⟨1,r⟩,run,fresh,pick,test⟩

#print axioms QuarterGate.eventOfSeen
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
