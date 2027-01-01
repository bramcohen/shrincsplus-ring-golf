import Uniform2752NoncePacketPlace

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

def indexOfSlot (d : Menu V) (s : Slot) := (d.visits.selected s).getD d.visits.dummy

def slotInfo (d : Menu V) (s : Slot) :=
  let a := indexOfSlot d s
  (d.visits.selected s,a,d.visits.val a,d.visits.E a,fun es => d.hidden es a)

structure MenuMatch (p : P) (d e : Menu V) : Prop where
  point : d.point = e.point
  profile : d.profile = e.profile
  cap : d.cap = e.cap
  active : ∀ z, z ≠ p → (d.active z ↔ e.active z)
  picked : ∀ z, z ≠ p → d.active z → ∀ s : Slot, s.p = widen (packed z) →
    slotInfo d s = slotInfo e s
  upper : ∀ q, (Physical.actualUpper d.keep).chain q →
    (d.operand q,d.operand (d.chainPacket q),fun es => d.upperRelease es q) =
    (e.operand q,e.operand (e.chainPacket q),fun es => e.upperRelease es q)

theorem MenuMatch.symm (m : MenuMatch p d e) : MenuMatch p e d where
  point := m.point.symm
  profile := m.profile.symm
  cap := m.cap.symm
  active := fun z ne => (m.active z ne).symm
  picked := fun z ne a s eq => (m.picked z ne ((m.active z ne).mpr a) s eq).symm
  upper := fun q h => (m.upper q h).symm

theorem slotFacts {s : Slot} (eq : slotInfo d s = slotInfo e s) :
    d.visits.selected s = e.visits.selected s ∧ indexOfSlot d s = indexOfSlot e s ∧
    let j := indexOfSlot d s
    d.visits.val j = e.visits.val j ∧ d.visits.E j = e.visits.E j ∧
    ∀ es, d.hidden es j ↔ e.hidden es j := by
  simp only [slotInfo,Prod.mk.injEq] at eq
  obtain ⟨sel,idx,val,ex,hide⟩ := eq
  rw [← idx] at val ex hide
  exact ⟨sel,idx,val,ex,fun es => Iff.of_eq (congrFun hide es)⟩

theorem selectUnary (d : Menu V) (h : Hash) (k : Physical.kind d.active r = .unary) :
    (d.M h).selU r = d.visits.selected (nextSlot r) := by
  simp only [Menu.M,middle,Physical.Examined.data,Physical.middleData,Physical.Examined.raw,k]

theorem selectHalf (d : Menu V) (h : Hash) (k : Physical.kind d.active r = .half) (b : Bool) :
    (d.M h).sel r b = indexOfSlot d (child r b) := by
  simp only [Menu.M,middle,Physical.Examined.data,Physical.middleData,Physical.Examined.raw,k,indexOfSlot]

theorem MenuMatch.slot (m : MenuMatch p d e) {h g : Hash}
    {u v : GateView Empty V} (md : u.md = d.M h) (me : v.md = e.M g)
    (hd : u.hid = d.hidden) (he : v.hid = e.hidden)
    (ne : packetPlace q ≠ p) (dc : u.md.decode q = some r) : SameSlot u v r := by
  rw [md] at dc
  have eq := (d.M h).dec_enc q r dc
  subst q
  have k := kindAgree m.active ne
  have valid : Physical.valid d.active r := by
    rcases m_test _ dc with a|a
    · exact ((Physical.unary_iff d.active r).mp a).1
    · exact ((Physical.half_iff d.active r).mp a).1
  obtain ⟨z,fit,active⟩ := valid
  have pick := m.picked z (by rwa [packetPlace_eq fit] at ne) active
  have one := slotFacts (pick (nextSlot r) fit.1)
  have two (b : Bool) := slotFacts (pick (child r b) fit.1)
  constructor
  · rw [md,me]; exact k
  · rw [md,me]
    intro a
    rw [selectUnary d h a,selectUnary e g (k.symm.trans a)]
    exact one.1
  · rw [md,me,hd,he]
    intro a j sel
    rw [selectUnary d h a] at sel
    have idx : indexOfSlot d (nextSlot r) = j := by simp [indexOfSlot,sel]
    have facts := one.2.2
    dsimp only at facts
    rw [idx] at facts
    exact ⟨facts.1,facts.2.2⟩
  · rw [md,me]
    intro a b
    rw [selectHalf d h a,selectHalf e g (k.symm.trans a)]
    exact (two b).2.1
  · rw [md,me,hd,he]
    intro a b
    rw [selectHalf d h a]
    exact (two b).2.2

#print axioms MenuMatch.symm
#print axioms slotFacts
#print axioms selectUnary
#print axioms selectHalf
#print axioms MenuMatch.slot
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
