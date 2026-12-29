import Uniform2752ReaderBoard
import Uniform2752CoupledUpper

/-! Price the four gate families from the same issue log used by
their answers. A live input test is determined before reading the
current word. Output marks are cleared separately by the board. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open Outer.Joint.ExtMeterB.Seed
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000
variable {sz : Sizes} {V : Type}

def testQuarter (Q : QData) (avail : History sz → Loc → Bool) (es : History sz)
    (r : Ring) : Bool := !(avail es (Q.zeros r).1 && avail es (Q.zeros r).2)

def testMiddle (M : MData V) (hid : History sz → V → Prop) (es : History sz)
    (r : Ring) : Prop :=
  match M.kind r with
  | .unary => ∃ j, M.selU r = some j ∧ hid es j
  | .half => M.Elig hid es r false ∨ M.Elig hid es r true
  | .none => False

theorem quarter_test {Q : QData} {avail : History sz → Loc → Bool} {es : History sz}
    {r : Ring} (hit : Q.Hit avail es r) : testQuarter Q avail es r = true := by
  rcases hit with ⟨x,_⟩ | ⟨_,y,_⟩
  · simp [testQuarter, x]
  · simp [testQuarter, y]

theorem middle_test {M : MData V} {hid : History sz → V → Prop} {es : History sz}
    {r : Ring} (hit : M.Hit hid es r) : testMiddle M hid es r := by
  unfold MData.Hit at hit
  unfold testMiddle
  cases e : M.kind r <;> rw [e] at hit
  · obtain ⟨j,e,h,_⟩ := hit
    exact ⟨j,e,h⟩
  · rcases hit with ⟨h,_⟩ | ⟨_,h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  · exact hit

structure Four (sz : Sizes) (V : Type) where
  U : UData (enlarged sz)
  R : RData
  Q : QData
  avail : History (enlarged sz) → Loc → Bool
  M : MData V
  hid : History (enlarged sz) → V → Prop
  vs : VarSel M
  fi : FixedIn M
  vo : ValOut M
  un : UniqueM M
  pl : PhysLive U
  quarterMark : Ring → Option ℕ
  middleMark : Ring → Option ℕ
  records : Query → Single
  upperMark : Query → Option ℕ
  start : Query → Prop
  otherUpper : Query → Single

namespace Four
variable (f : Four sz V)

def gates := fams4 (K := Empty) f.U f.R f.Q f.avail f.M f.hid f.vs f.fi f.vo f.un f.pl

def upperChoice (q : Query) : Single :=
  if f.U.chain q then
    if f.start q then .start (f.upperMark q) else .chain (f.upperMark q)
  else f.otherUpper q

def choose (es : List (Entry sz)) (s : GCell f.gates) : Single :=
  let hs := es.map Gated.pack
  match s with
  | ⟨⟨0,_⟩, r⟩ => .quarter (testQuarter f.Q f.avail hs r) (f.quarterMark r)
  | ⟨⟨1,_⟩, r⟩ => .middle (decide (testMiddle f.M f.hid hs r)) (f.middleMark r)
  | ⟨⟨2,_⟩, c⟩ => f.records (show {q // q ∈ f.R.cells} from c).1
  | ⟨⟨3,_⟩, c⟩ => f.upperChoice (show {q // q ∈ f.U.cells} from c).1

open Outer.Joint.ExtMeter

def charged (j : Fin 4) (b : Bid) : Prop :=
  match j with
  | ⟨0,_⟩ => b.lowFee = Uniform2754.Menu.m
  | ⟨1,_⟩ => b.middleLive = true
  | ⟨2,_⟩ => False
  | ⟨3,_⟩ => b.highFee = rateP0 ∨ b.highFee = rateC

private theorem upper_charge (q : Query) (h : f.U.chain q) :
    charged 3 (f.upperChoice q).action.bid := by
  rw [upperChoice, if_pos h]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem charge (es : List (Entry sz)) (s : GCell f.gates)
    (v : View (Empty × Coord))
    (h : (f.gates s.1).Hit (es.map Gated.pack) s.2 v) :
    charged s.1 (f.choose es s).action.bid := by
  obtain ⟨j,c⟩ := s
  simp only at h ⊢
  match j, c, h with
  | ⟨0,_⟩, r, hit =>
    have on := quarter_test (Q := f.Q) (avail := f.avail) (es := es.map Gated.pack) (r := r) hit
    change (Single.quarter (testQuarter f.Q f.avail (es.map Gated.pack) r)
      (f.quarterMark r)).action.bid.lowFee = Uniform2754.Menu.m
    rw [on] <;> rfl
  | ⟨1,_⟩, r, hit =>
    have on := middle_test (M := f.M) (hid := f.hid) (es := es.map Gated.pack) (r := r) hit
    change (Single.middle (decide (testMiddle f.M f.hid (es.map Gated.pack) r))
      (f.middleMark r)).action.bid.middleLive = true
    rw [decide_eq_true on] <;> rfl
  | ⟨2,_⟩, _, hit => exact False.elim hit
  | ⟨3,_⟩, c, hit =>
    let q := (show {q // q ∈ f.U.cells} from c).1
    have hh : f.U.Hit (es.map Gated.pack) q := hit
    exact f.upper_charge q hh.1

theorem preserved (j : Fin 4) (s : Single) (free : Prop) (h : charged j s.action.bid) :
    charged j (s.marked free).action.bid := by
  obtain ⟨lo,mi,hi⟩ := s.price free
  match j with
  | ⟨0,_⟩ => exact lo.trans h
  | ⟨1,_⟩ => exact mi.trans h
  | ⟨2,_⟩ => exact h
  | ⟨3,_⟩ => exact Or.imp (hi.trans ·) (hi.trans ·) h

end Four
end
end Uniform2754.Compiler.Tape.ReaderService
