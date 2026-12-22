import Uniform2754IncompleteD1MaskRate
import Uniform2754IncompleteD1RateDot
import Uniform2754IncompleteD1ParcelCollect
import Uniform2754IncompleteD1ParcelPrune

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (rateDot sparseRates)
set_option Elab.async false

def moveRate (r : Row) (t : ℕ) (s : State) (v : Move) (m : Marks) :=
  maskRate (if 8 ≤ t ∧ t < 32 then 8+t%4 else t) t (t == r.last) s.center v.check m

def closeRow (r : Row) (t : ℕ) (s : State) (ms : ℕ → Marks) (n w x : ℕ) (v : Move) :=
  rateDot w n x (sparseRates w n x (fun i => moveRate r t s v (ms i)))

def closedParcel (r : Row) (t : ℕ) (s : State) (a j w x : ℕ) (v : Move) : Parcel :=
  let ms := maskDict (t%4) a
  let pay := closeRow r t s (fun i => ms.getD i {}) ms.length w x v
  ⟨target r t s {} v, 0, s.center.choose j * v.weight * 2^(128-v.shift) * pay, 1⟩

def closedParcels (r : Row) (t : ℕ) (s : State) (a w x : ℕ) :=
  (List.range (s.center+1)).flatMap fun j =>
    if t == r.last && j != s.center then [] else
      (uniformMoves r t s j).map (closedParcel r t s a j w x)

def paidPhase (r : Row) (t : ℕ) := if closing r t then 0 else t%4+1

def paidShift (r : Row) (t : ℕ) := if closing r t then 176 else 128

def paidBound (r : Row) (t b : ℕ) := if closing r t then 2 else 2^(12+b)

def PackedRow.ready (r : Row) (t w b : ℕ) (x : PackedRow) :=
  let s := x.state.reset r t
  decide (x.active ≤ activeLimit (t%4) ∧ x.active ≤ s.center ∧ s.center ≤ 30) &&
    _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) x.active).length b x.word

def PackedRow.emit (r : Row) (t w : ℕ) (x : PackedRow) :=
  let s := x.state.reset r t
  if closing r t then closedParcels r t s x.active w x.word
  else openParcels r t s x.active w x.word

def dateParcels (r : Row) (t w : ℕ) (xs : List PackedRow) :=
  (xs.flatMap (PackedRow.emit r t w)).filter keepParcel

def dateReady (r : Row) (t w b : ℕ) (xs : List PackedRow) :=
  let s := paidShift r t
  decide (b+65 ≤ w ∧ s ≤ w) &&
    xs.all (PackedRow.ready r t w b) &&
    (groupParcels (dateParcels r t w xs)).all (groupOK (w-s) s (paidBound r t b))

def dateRows (r : Row) (t w : ℕ) (xs : List PackedRow) :=
  let s := paidShift r t
  collectRows (paidPhase r t) w (w-s) s (dateParcels r t w xs)

def runRows (r : Row) (w : ℕ) : ℕ → List PackedRow → List PackedRow
  | 0, xs => xs
  | n+1, xs => runRows r w n (dateRows r (r.last-n) w xs)

def runReady (r : Row) (w b : ℕ) : ℕ → List PackedRow → Bool
  | 0, _ => true
  | n+1, xs => dateReady r (r.last-n) w b xs &&
      runReady r w b n (dateRows r (r.last-n) w xs)

#print axioms runReady
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
