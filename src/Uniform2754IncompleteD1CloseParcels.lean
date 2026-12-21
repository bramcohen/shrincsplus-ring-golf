import Uniform2754IncompleteD1ParcelRoot
import Uniform2754IncompleteD1CloseDict
import Uniform2754IncompleteD1OpenParcels

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def closedParcel (r : Row) (t : ℕ) (s : State) (a j w x : ℕ) (v : Move) : Parcel :=
  let ms := maskDict (t%4) a
  let pay := closeRow r t s (fun i => ms.getD i {}) ms.length w x v
  ⟨target r t s {} v, 0, s.center.choose j * v.weight * 2^(128-v.shift) * pay, 1⟩

def closedParcels (r : Row) (t : ℕ) (s : State) (a w x : ℕ) :=
  (List.range (s.center+1)).flatMap fun j =>
    if t == r.last && j != s.center then [] else
      (uniformMoves r t s j).map (closedParcel r t s a j w x)

theorem closedParcelEq {r : Row} {t : ℕ} (cl : closing r t = true)
    (s : State) (a j w x : ℕ) (v : Move) (f : State → ℚ) (hw : 0 < w) (le : v.shift ≤ 128) :
    let ms := maskDict (t%4) a
    Parcel.value 0 w f (closedParcel r t s a j w x v) =
      (2:ℚ)^176 * s.center.choose j *
        ((closeRow r t s (fun i => ms.getD i {}) ms.length w x v : ℚ) * closePay r t f s v) := by
  have dest : masked (target r t s {} v) {} = target r t s {} v := by
    simp only [target,cl,if_true]
    rfl
  dsimp only [Parcel.value,closedParcel]
  rw [rootValue hw,dest,closeScale le]
  rfl

theorem closedParcelsEq {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (source : State) (a : ℕ)
    (ha : a ≤ activeLimit (t%4)) (le : a ≤ (source.reset r t).center)
    (cap : (source.reset r t).center ≤ 30)
    {w x b : ℕ} (pad : b+65 ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true) :
    let s := source.reset r t
    ((closedParcels r t s a w x).map (Parcel.value 0 w f)).sum =
      (2:ℚ)^176 * rowValue (t%4) w (step rankPrice r t f) source a x := by
  let s := source.reset r t
  dsimp only [rowValue]
  rw [closeDict cl f source a ha le pad src,closedParcels,flatRangeSum,binomial,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold closeResult
  split
  · simp
  rw [List.map_map,←mul_assoc]
  apply scaledMapSum
  intro v hv
  exact closedParcelEq cl s a j w x v f (by omega) (uniformShift cap hv)

#print axioms closedParcelsEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
