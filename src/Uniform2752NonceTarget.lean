import Uniform2752NonceEvent

/-! Event classification on the target grid and transfer of the public ask. See NonceRun2752.md. -/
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
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
variable {Ω C : Type} {N : ℕ} {D : Finset Query}
    {B : Draw Ω K V N D} {ω : {o // B.usable o}} {i j : Half}
    {v : Trial K} {a : VisitWitness v D C p}

theorem seenOnDraw (draw : OnDraw v B ω i j) (event : v.E u)
    (diff : Marker.middlePlace v.p v.tree v.x (B.gate ω i j).M (B.gate ω i j).hid loc u ≠ some p) :
    (viewOf (B.gate ω i j)).seen loc p v u := by
  rw [draw.event] at event
  unfold GateView.seen
  rw [draw.service,draw.tree,draw.labels] at diff ⊢
  let G := B.gate ω i j
  rcases event with de|oe
  · obtain ⟨q,k,es,rel,c,μ,run,fresh,dc,missed⟩ := de
    refine ⟨q,es,⟨k,rel,run⟩,fresh,.inl ⟨c,μ,?_⟩⟩
    simp only [viewOf,B.hd]
    exact ⟨dc,missed⟩
  · obtain ⟨q,k,es,rel,run,fresh,hit⟩ := other_event_cases4 (K := K)
      G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl
      (B.layer ω) (B.labels ω) (B.tree ω) (B.suffix ω) u oe
    have ask : Ask (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) u q es :=
      ⟨k,rel,run⟩
    refine ⟨q,es,ask,fresh,.inr ?_⟩
    rcases hit with quarter|⟨r,dc,test⟩|upper
    · exact .inl quarter
    · refine .inr (.inr ⟨?_,r,dc,test⟩)
      intro eq
      exact diff ((Marker.middle_identified _ _ _ G.M G.hid loc ask
        ⟨q,es,r,ask,fresh,dc,test⟩).trans (congrArg some eq))
    · exact .inr (.inl upper)

theorem sourceAsk (lt : u < a.stop) (same : sessionAt a.old u = sessionAt v u)
    (ag : v.Agree u) {q : Query} {es : History CappedWriter.size}
    (ask : Ask v.p v.tree v.x u q es) : Ask a.old.p a.old.tree a.old.x u q es := by
  obtain ⟨k,rel,e⟩ := ask
  have old := prefix_agree programs a.old.sk a.old.h a.old.p a.old.tree a.old.x a.agree u lt.le
  have here : (Run a.old.p a.old.tree a.old.x u).1 = (Raw.ask q k,es) :=
    (congrArg Prod.fst old.symm).trans (same.trans
      (congrArg Prod.fst ((show real programs v.sk v.h v.p v.tree u = _ from ag).trans e)))
  exact ⟨k,(Run a.old.p a.old.tree a.old.x u).2,Prod.ext here rfl⟩

#print axioms seenOnDraw
#print axioms sourceAsk
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
