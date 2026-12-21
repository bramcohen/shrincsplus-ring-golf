import Uniform2754IncompleteD1RouteRow
import Uniform2754IncompleteD1ParcelSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

structure Parcel where
  dest : State
  active : ℕ
  factor : ℕ
  word : ℕ

def rowValue (phase w : ℕ) (f : State → ℚ) (s : State) (a x : ℕ) :=
  let ms := maskDict phase a
  ∑ i ∈ range ms.length, (digit w i x : ℚ) * f (masked s (ms.getD i {}))

def Parcel.value (phase w : ℕ) (f : State → ℚ) (p : Parcel) :=
  (p.factor : ℚ) * rowValue phase w f p.dest p.active p.word

def openParcel (r : Row) (t : ℕ) (s : State) (a h j w x : ℕ) (v : Move) : Parcel :=
  let i := routeNumber a s.center h v.check
  let e := openCell (t%4) a i
  ⟨masked (target r t s {} v) {}, cellDest a i,
    (s.center-a).choose j * v.weight * 2^(128-v.shift), e.run w x⟩

def openParcels (r : Row) (t : ℕ) (s : State) (a w x : ℕ) :=
  (List.range (a+1)).flatMap fun h =>
    (List.range (s.center-a+1)).flatMap fun j =>
      (uniformMoves r t s (j+h)).map (openParcel r t s a h j w x)

theorem openParcelEq (r : Row) (t : ℕ) (s : State) (a h j w x : ℕ) (v : Move)
    (f : State → ℚ) (le : v.shift ≤ 128) :
    Parcel.value (t%4+1) w f (openParcel r t s a h j w x v) =
      (2:ℚ)^128 * (s.center-a).choose j *
        ((v.weight : ℚ) / 2^v.shift * openOut r t f s a h w x v) := by
  exact factorShift le _ _ (openOut r t f s a h w x v)

#print axioms openParcelEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
