import Uniform2754HighEndpointAggregate
import Uniform2754LateProjBill
import Uniform2754HighEndpointLink

/-! The marker invoice using the same numerator format as the late bill. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ProjBill
open _root_.Uniform2754.EndColumn Finset
open Reentry.Uniform2754.HighSource.LateCount.Full (Profile)

theorem column_coeff (a h z n d : ℕ) :
    (cN ⟨a,h,z⟩ n).getD d 0 = elem a h z n d * d.factorial := by
  induction n generalizing d with
  | zero => cases d <;> simp [cN,elem]
  | succ n ih =>
    rw [cN,step_getD,ih]
    cases d with
    | zero => simp [elem]
    | succ d =>
      rw [if_neg (by omega),Nat.add_sub_cancel,ih,elem,Nat.factorial_succ]
      change _ + _ * rate a h z n * _ = _
      ring

theorem column_SN (num : List ℕ) (n d : ℕ) (ok : bound num n < radix) :
    SN num n d = moment num n d := by
  rw [decode num n d ok]
  simp only [SN,_root_.Uniform2754.EndColumn.aggregate,column_coeff,Finset.sum_mul,mul_assoc]

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ProjBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ProjBill
open _root_.Uniform2754.EndColumn Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full (grid)
open scoped Classical

def markerBill (k : Fin 3) (n j sz : ℕ) (num : List ℕ) : ℚ :=
  cellWeight k (n-1) j * ∑ c ∈ range 3, ∑ d ∈ range (n+1),
    if min 11 (c+d) = sz then
      (_root_.Uniform2754.EndCovers.coeff c d : ℚ) *
        (Load.unitCap k * 2 / 2^256 * (degreeScale k.val (j+1) / 2048)^d *
          (moment num n d : ℚ) / 2) * ((2 * n : ℚ) / 2 ^ min 11 (45 - j)) *
        (_root_.Uniform2754.EndMarker.markDouble c d : ℚ) / 1024 ^ c
    else 0

theorem markerBill_eq (k : Fin 3) (n j sz : ℕ) (num : List ℕ)
    (ok : bound num n < radix) :
    reviewProjected (cellWeight k (n-1) j)
        (fun d => LateCount.Full.total (grid n) (massOf k num) k n j d / 2) n j sz =
      markerBill k n j sz num := by
  unfold reviewProjected markerBill
  simp only [_root_.Uniform2754.EndCoverWired.genCount_eq_coeff,total_eq,column_SN num n _ ok]

#print axioms markerBill_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
