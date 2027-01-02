import Uniform2752NoncePicked

/-! The installed menu recovers exactly the fields read by an input test. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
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

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}
    (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (tr : Ω × Half × Half → Trial Empty)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2754.Compiler.Tape.ReaderService
open Physical (fits fits_unique ring_inj m_test nextSlot child Slot packed)
variable {p : P} {q : Query} {r : Ring} {d e : Menu V}

def menuView (d : Menu V) (S : Loc → BitVec 256) (h : Hash) : GateView Empty V :=
  ⟨d.layer S h,d.Q S h,d.release h,d.M h,d.hidden,d.upper h⟩

theorem MenuMatch.fields (m : MenuMatch p d e) {S T : Loc → BitVec 256} {h g : Hash}
    (labels : U S h = U T g) (rel : d.release h = e.release g) :
    SameFields packetPlace p (menuView d S h) (menuView e T g) where
  deep := rfl
  missing := by
    funext es c
    change miss (d.layer S h) es c = miss (e.layer T g) es c
    have kd : kind (d.layer S h) c.1 = form c.1 := rfl
    have ke : kind (e.layer T g) c.1 = form c.1 := rfl
    have rd : (d.layer S h).avail = d.release h := rfl
    have re : (e.layer T g).avail = e.release g := rfl
    simp only [miss,kd,ke,rd,re,rel]
  labels := labels
  quarter := rfl
  zeros := rfl
  values := labels
  available := rel
  cells := by
    intro q ch
    let a := Physical.actualUpper e.keep
    exact (Physical.finiteCells_iff a.mem (fun q h => (a.header q h).1) q).mpr (.inl ch)
  chain := rfl
  give := fun q ch es => congrFun (congrArg (fun v => v.2.2) (m.upper q ch)) es
  operand := fun q _ ch =>
    ⟨congrArg Prod.fst (m.upper q ch),congrArg (fun v => v.2.1) (m.upper q ch)⟩
  middle := fun _ ne => middle_eq h g m.active ne
  slot := by
    intro q ne r dc
    exact m.slot (h := h) (g := g) rfl rfl rfl rfl ne dc

def menuRecipe (secret : C → SecretKey) (rebuild : C → P → Hash → Menu V) : Recipe C V where
  loc := packetPlace
  active := fun b p h => (rebuild b p h).active
  view := fun b p h => menuView (rebuild b p h) (sampled (secret b) h) h

variable {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}

theorem savedView (a : Attached d S h sk G) (keep : Keeps G D H)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (md : G.M = d.M h) (hid : G.hid = d.hidden) (up : G.U = d.upper h)
    (m : MenuMatch p d e) :
    let v := menuView e (sampled sk (snapshot p D H)) (snapshot p D H)
    SameFields packetPlace p (viewOf G) v ∧ SameFields packetPlace p v (viewOf G) := by
  have eq : viewOf G = menuView d S h := by
    unfold viewOf menuView
    rw [a.layer,a.quarter,a.release,md,hid,up]
  have labels := savedLabels a keep deep p
  have rel : d.release h = e.release (snapshot p D H) := by
    rw [← a.release,savedRelease a keep messages p]
    unfold Menu.release
    rw [m.point,m.profile,m.cap]
  rw [eq]
  exact ⟨m.fields labels.symm rel,m.symm.fields labels rel.symm⟩

#print axioms MenuMatch.fields
#print axioms savedView
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
