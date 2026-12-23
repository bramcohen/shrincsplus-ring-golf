import Uniform2754IncompleteD1Parcel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit Below guard guardIff)
open _root_.Uniform2754.D1.Fresh (Scatter foldNatSum)
set_option Elab.async false

theorem scatterCap {w n k b x : ℕ} (p : ℕ → Scatter)
    (src : Below w (2^b) x) (pad : 12+b ≤ w)
    (cap : Scatter.weightSum k p < 2^12) :
    Below w (2^(12+b)) (Scatter.packed w n k p x) := by
  have bound : Scatter.weightSum k p * 2^b < 2^(12+b) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right cap (by positivity)
  intro d
  rw [Scatter.packedRead p src (by positivity)
    (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) pad)),←Scatter.scatterDot]
  rw [Scatter.weightSum,foldNatSum,sum_mul] at bound
  refine lt_of_le_of_lt (sum_le_sum ?_) bound
  intro i _
  exact Nat.mul_le_mul_left _ (Scatter.transferBelow src (by positivity) n (p i) d).le

theorem openParcelCap {r : Row} {t : ℕ} (op : closing r t = false)
    {s : State} {a w x b : ℕ} (ha : a ≤ activeLimit (t%4)) (le : a ≤ s.center)
    (pad : 12+b ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true)
    {q : Parcel} (mem : q ∈ openParcels r t s a w x) :
    Below w (2^(12+b)) q.word := by
  obtain ⟨h,hh,hj⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,hv⟩ := List.mem_flatMap.mp hj
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
  have hp : t%4 < 3 := by simp [closing] at op; omega
  have hi : routeNumber a s.center h v.check < 7+2*a := by
    have keep := List.mem_range.mp hh
    unfold activeLimit at ha
    cases v.check <;> simp only [routeNumber] <;> split_ifs at * <;> omega
  have valid := openCellValid hp ha hi
  rw [RouteAudit.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  dsimp only [openParcel,RouteAudit.run]
  exact scatterCap _ ((guardIff (by omega) (by omega)).mp src).2 pad valid.1.1

#print axioms openParcelCap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
