import Uniform2752NoncePicked
/-! Selected menu indices suffice for the middle test. See NonceRun2752.md. -/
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

def UpperMatch (d e : Menu V) : Prop :=
  ∀ q, (Physical.actualUpper d.keep).chain q →
    (d.operand q,d.operand (d.chainPacket q),fun es => d.upperRelease es q) =
    (e.operand q,e.operand (e.chainPacket q),fun es => e.upperRelease es q)

theorem MenuMatch.upperMatch (m : MenuMatch p d e) : UpperMatch d e := m.upper

#print axioms MenuMatch.upperMatch
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
