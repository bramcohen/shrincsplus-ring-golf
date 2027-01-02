import Uniform2752NonceMarkedFacts
import Uniform2752NonceMenuView

/-! Compare the two attached gates at a history of the old run. See NoncePriorRelease2752. -/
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

variable {S T : Loc → BitVec 256} {h g H L : Hash} {x y : SecretKey}
    {G F : ReaderGateP CappedWriter.size Empty V}

theorem markedHit (a : Attached d S h x G) (b : Attached e T g y F)
    (keep : Keeps G D H) (held : Keeps F D L)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (md : G.M = d.M h) (hid : G.hid = d.hidden) (up : G.U = d.upper h)
    (md' : F.M = e.M g) (hid' : F.hid = e.hidden) (up' : F.U = e.upper g)
    (keyEq : x = y) (same : ∀ q ∈ D, Away p q → H q = L q)
    (m : MenuMatch p d {e with upperRelease := d.upperRelease})
    {es : History CappedWriter.size}
    (past : ∀ r, G.U.chain r → G.U.uavail es r = F.U.uavail es r)
    (test : (viewOf F).hit packetPlace p q es) :
    (viewOf G).hit packetPlace p q es := by
  let aux := {e with upperRelease := d.upperRelease}
  have snap : snapshot p D H = snapshot p D L := by
    funext r
    unfold snapshot
    split
    · rename_i hr
      exact same r hr.1 hr.2
    · rfl
  have left : viewOf G = menuView d S h := by
    unfold viewOf menuView
    rw [a.layer,a.quarter,a.release,md,hid,up]
  have right : viewOf F = menuView e T g := by
    unfold viewOf menuView
    rw [b.layer,b.quarter,b.release,md',hid',up']
  have labels : U S h = U T g := by
    rw [← savedLabels a keep deep p,← savedLabels b held deep p,keyEq,snap]
  have rel : d.release h = aux.release g := by
    change d.release h = e.release g
    rw [← a.release,← b.release,savedRelease a keep messages p,savedRelease b held messages p,snap]
    unfold Menu.release
    rw [m.point,m.profile,m.cap]
  rw [right] at test
  rw [left]
  apply (m.symm.fields labels.symm rel.symm).hit
  rcases test with first|second|⟨mem,ch,give,op⟩|last
  · exact .inl first
  · exact .inr (.inl second)
  · rw [up,up'] at past
    exact .inr (.inr (.inl ⟨mem,ch,(past q ch).trans give,op⟩))
  · exact .inr (.inr (.inr last))

#print axioms markedHit
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
