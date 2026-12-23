import Uniform2754IncompleteD1SurvivorChunk
import Uniform2754IncompleteD1SurvivorShift
import Uniform2754IncompleteD1ParcelCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem uniformMovesShift {s : State} {j h : ℕ} (hj : j+h < s.center)
    (r : Row) (t : ℕ) :
    uniformMoves r t s (j+h) = (uniformMoves r t s h).map (addCenters j) := by
  unfold uniformMoves
  rw [List.map_flatMap]
  apply congrArg (fun g => List.flatMap g _)
  funext mode
  rw [movesShift hj,movesShift (by omega : h < s.center),List.map_map]
  apply congrArg (fun g => List.map g _)
  funext v
  simp only [Function.comp_apply,addCenters,Nat.add_assoc]

theorem openMoveShift {s : State} {j h : ℕ} (hj : j+h < s.center)
    (r : Row) (t a w x : ℕ) :
    (uniformMoves r t s (j+h)).map (openParcel r t s a h j w x) =
      ((uniformMoves r t s h).map (openParcel r t s a h 0 w x)).map
        (Parcel.atCount (s.center-a) j) := by
  rw [uniformMovesShift hj,List.map_map,List.map_map]
  apply congrArg (fun g => List.map g _)
  funext v
  simp only [Function.comp_apply,Parcel.atCount,openParcel,Nat.choose_zero_right,one_mul,Nat.mul_assoc]
  rfl

def strictParcels (r : Row) (t : ℕ) (s : State) (a h w x : ℕ) :=
  ((uniformMoves r t s h).map (openParcel r t s a h 0 w x)).map
    (Parcel.expandCounts (t%4+1) w (s.center-a))

theorem strictParcelsEq {r : Row} {t : ℕ} (op : closing r t = false)
    {s : State} {a h w x b : ℕ} (ha : a ≤ activeLimit (t%4)) (le : a ≤ s.center)
    (cap : s.center ≤ 30) (keep : h ≤ a) (pad : b+42 ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true)
    (f : State → ℚ) :
    ((strictParcels r t s a h w x).map (Parcel.countValue (t%4+1) w 30 f)).sum =
      ∑ j ∈ range (s.center-a),
        (((uniformMoves r t s (j+h)).map (openParcel r t s a h j w x)).map
          (Parcel.value (t%4+1) w f)).sum := by
  have bound (p : Parcel) (hp : p ∈ (uniformMoves r t s h).map (openParcel r t s a h 0 w x)) :
      _root_.Uniform2754.SideEval.Wide.Below w (2^(12+b)) p.word := by
    refine openParcelCap op ha le (by omega) src ?_
    refine List.mem_flatMap.mpr ⟨h,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),?_⟩
    rwa [Nat.zero_add]
  rw [strictParcels,countListEq (by omega) (by omega) _ f _ bound]
  apply sum_congr rfl
  intro j hj
  rw [openMoveShift (by have := mem_range.mp hj; omega)]

#print axioms strictParcelsEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
