import ReaderPosteriorKernel2752

/-! Fresh tags and observation heads from the same decoded slot.
See ReaderPosteriorTags2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 SignerLog)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Images (RawTable Bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab FibTab msg start)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2752.Reader.ForwardLeaves (forwardLeaves forwardLeaves_pos)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.Prep (Leaves)
open Uniform2752.Reader.QuarterShift (phiShift)
open Uniform2752.Reuse.Mask.LogRows (decisions failure)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 240000

variable {D : Finset Query}
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)
    (a : Adversary SignerLog.sub.sizes)

abbrev PosteriorRows :=
  Rows (posteriorTags hb input readCarry a) a D
    (Fin (posteriorDecoded hb input readCarry book present).N)

variable (e : PosteriorRows hb input readCarry book present a)

def posteriorRowValue : PosteriorValue :=
  (posteriorDecoded hb input readCarry book present).dec e.2.1.1 e.2.2.1 e.2.2.2.2

def posteriorRowShifted : Tables D :=
  phiShift D book (posteriorRowValue hb input readCarry book present a e).1 e.2.2.1

def posteriorFresh : Bool :=
  posteriorGood hb input (posteriorRowShifted hb input readCarry book present a e)

def posteriorObsHead : Starts × DigTab :=
  (fun m => start ((posteriorRowValue hb input readCarry book present a e).2.1 m),
   fun rm => posteriorDecoderAt hb input readCarry e.2.1.1
     (posteriorRowShifted hb input readCarry book present a e) (msgWords present e.2.2.1 rm))

theorem posteriorDecoderAt_spliceMsg (raw : RawTable) (h : Tables D)
    (dummy : ↥msgCoordinates → BitVec 256) :
    posteriorDecoderAt hb input readCarry raw (spliceMsg h dummy) =
      posteriorDecoderAt hb input readCarry raw h := by
  simp only [posteriorDecoderAt, posteriorScan_spliceMsg, paidDecisions_spliceMsg]

theorem posteriorRow_live_fiber (on : posteriorFresh hb input readCarry book present a e = true) :
    ∃ fib : FibTab, (posteriorRowValue hb input readCarry book present a e).2.2.2.2 = some fib ∧
      0 < sfWeight (posteriorDecoderAt hb input readCarry e.2.1.1
        (posteriorRowShifted hb input readCarry book present a e)) fib := by
  have pos := (posteriorDecoded hb input readCarry book present).mass_pos_at_slot
    e.2.1.1 e.2.2.1 e.2.2.2.2
  exact posteriorProductWt_live_fiber _ _ _ _ on pos

private theorem coinTicket_pos (c : Tickets (coinSample a).law.wt) :
    0 < (coinSample a).law.wt c.1 := by
  have count : (0 : ℚ) < copies (coinSample a).law.wt c.1 := by
    exact_mod_cast Nat.zero_lt_of_lt c.2.isLt
  rw [copies_cast _ (coinSample a).law.pos] at count
  exact pos_of_mul_pos_right count (by positivity)

def posteriorRowSpliced : Tables D :=
  spliceMsg (posteriorRowShifted hb input readCarry book present a e)
    (posteriorRowValue hb input readCarry book present a e).2.2.2.1

def posteriorRowTag (fib : FibTab)
    (on : posteriorFresh hb input readCarry book present a e = true)
    (atFiber : (posteriorRowValue hb input readCarry book present a e).2.2.2.2 = some fib) :
    (posteriorTags hb input readCarry a).B := by
  let L := (forwardLeaves D hb (paidBase hb input)).2.2
  let h := posteriorRowShifted hb input readCarry book present a e
  let dummy := (posteriorRowValue hb input readCarry book present a e).2.2.2.1
  let k := (e.2.1.1, (posteriorRowValue hb input readCarry book present a e).2.2.1,
    posteriorRowSpliced hb input readCarry book present a e)
  let z : (forwardLeaves D hb (paidBase hb input)).1 := ⟨(k.1, k.2.1), (), k.2.2⟩
  have usableAt : usable (failure hb (paidBase hb input) (L.key z)) := by
    change usable (decisions hb (paidBase hb input) (spliceMsg h dummy))
    rw [paidDecisions_spliceMsg]
    exact of_decide_eq_true on
  have massAt : 0 < L.mass (L.key z) := by
    unfold Leaves.mass
    exact Finset.sum_pos (fun i _ => forwardLeaves_pos D hb (paidBase hb input) i)
      ⟨z, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let live : L.LiveLeaf (fun key => usable (failure hb (paidBase hb input) key)) :=
    ⟨z, ⟨usableAt, massAt⟩⟩
  have keyFiberPos : 0 < sfWeight
      (decoderP point2752 (posteriorScan readCarry (L.key z).1 (L.key z).2.2)
        (failure hb (paidBase hb input) (L.key z))) fib := by
    change 0 < sfWeight (posteriorDecoderAt hb input readCarry e.2.1.1 (spliceMsg h dummy)) fib
    rw [posteriorDecoderAt_spliceMsg]
    obtain ⟨fiber, fiberEq, fiberPos⟩ := posteriorRow_live_fiber hb input readCarry book present a e on
    rw [atFiber] at fiberEq
    rw [← Option.some.inj fiberEq] at fiberPos
    exact fiberPos
  exact ⟨live, ⟨⟨e.2.2.2.1.1, coinTicket_pos a e.2.2.2.1⟩, ⟨fib, keyFiberPos⟩⟩⟩

def posteriorTagRow : Option (posteriorTags hb input readCarry a).B :=
  if on : posteriorFresh hb input readCarry book present a e = true then
    match atFiber : (posteriorRowValue hb input readCarry book present a e).2.2.2.2 with
    | some fib => some (posteriorRowTag hb input readCarry book present a e fib on atFiber)
    | none => none
  else none

theorem posteriorTagRow_dead (off : posteriorFresh hb input readCarry book present a e = false) :
    posteriorTagRow hb input readCarry book present a e = none := by
  simp [posteriorTagRow, off]

theorem posteriorTagRow_live (on : posteriorFresh hb input readCarry book present a e = true) :
    ∃ tag, posteriorTagRow hb input readCarry book present a e = some tag := by
  obtain ⟨fib, eq, _⟩ := posteriorRow_live_fiber hb input readCarry book present a e on
  exact ⟨posteriorRowTag hb input readCarry book present a e fib on eq, by
    simp [posteriorTagRow, on, eq]⟩

#print axioms posteriorDecoderAt_spliceMsg
#print axioms posteriorRow_live_fiber
#print axioms posteriorTagRow_dead
#print axioms posteriorTagRow_live
end
end Uniform2752.Reader.ConcreteKernel
