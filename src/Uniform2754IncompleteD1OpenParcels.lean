import Uniform2754IncompleteD1Parcel
import Uniform2754IncompleteD1OpenLayer
import Uniform2754IncompleteD1MoveCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem uniformShift {r : Row} {t i : ℕ} {s : State} {v : Move}
    (cap : s.center ≤ 30) (hv : v ∈ uniformMoves r t s i) : v.shift ≤ 128 := by
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hv
  exact (moveCap hm).trans (by omega)

theorem openParcelsEq {r : Row} {t : ℕ} (op : closing r t = false)
    (p : Price) (f : State → ℚ) (source : State) (a : ℕ)
    (ha : a ≤ activeLimit (t%4)) (le : a ≤ (source.reset r t).center)
    (cap : (source.reset r t).center ≤ 30)
    {w x b : ℕ} (pad : 12+b ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true) :
    let s := source.reset r t
    ((openParcels r t s a w x).map (Parcel.value (t%4+1) w f)).sum =
      (2:ℚ)^128 * rowValue (t%4) w (step p r t f) source a x := by
  let s := source.reset r t
  dsimp only [rowValue]
  rw [openLayer op p f source a ha le pad src,openParcels,flatRangeSum,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [flatRangeSum,binomial,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [List.map_map,←mul_assoc]
  apply scaledMapSum
  intro v hv
  exact openParcelEq r t s a h j w x v f (uniformShift cap hv)

#print axioms openParcelsEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
