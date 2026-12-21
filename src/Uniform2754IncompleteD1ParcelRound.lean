import Uniform2754IncompleteD1Parcel
import Uniform2754IncompleteD1RowCeiling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit Below)
open _root_.Uniform2754.D1.Fresh (rowCeil rowCeilSum)
set_option Elab.async false

def parcelWord (xs : List Parcel) := (xs.map fun p => p.factor * p.word).sum
def parcelWeight (xs : List Parcel) := (xs.map Parcel.factor).sum

theorem parcelSumGet {α : Type} [AddCommMonoid α] (xs : List Parcel) (f : Parcel → α) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  calc
    _ = ((List.ofFn xs.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

theorem parcelRound {w n k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (xs : List Parcel) (src : ∀ p ∈ xs, Below w B p.word)
    (room : parcelWeight xs * B + (2^s-1) < 2^(k+s)) (i : ℕ) (hi : i < n) :
    (∑ j : Fin xs.length, (xs.get j).factor * digit w i (xs.get j).word) ≤
      2^s * digit w i (rowCeil w n k s (parcelWord xs)) := by
  rw [parcelWeight,parcelSumGet] at room
  rw [parcelWord,parcelSumGet]
  exact rowCeilSum hw hk univ (fun j => (xs.get j).factor) (fun j => (xs.get j).word)
    (fun j _ => src _ (List.get_mem xs j)) room i hi

#print axioms parcelRound
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
