import Uniform2754CarrierFourthRoute
import Uniform2754CarrierFourthScatter

/-! Read one physical block at a fixed future reuse coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial _root_.Uniform2754.CarrierDerivative.FourthMenu
noncomputable section
set_option maxHeartbeats 2000000

def value (T : Table) (w : Block) (lo hi d x : ℕ) :=
  ∑ r ∈ range (w.departures+1),
    localFee false w (w.returns+r) * ((w.returns+r).factorial : ℚ) *
      TwoPool.tableMoment T w.survivors (d+(w.returns+r)) lo hi (w.returns+r) x

theorem through_coeff (T : Table) (w : Block) (valid : w.valid) (lo hi u a b M y : ℕ)
    (size : w.fresh+w.early+M=u) (grp : a ≤ M ∧ M ≤ b) :
    let v := w.marks-w.early
    (through T w lo hi u a b).coeff y =
      if v ≤ M then ∑ x ∈ range (M-v+1), value T w lo hi (M-v) x * factor v x y
      else 0 := by
  dsimp only
  rw [through_eq T w valid lo hi u a b M size grp]
  split
  · rw [finsetSum_coeff]
    simp only [value,sum_mul]
    rw [sum_comm (s:=range (M-(w.marks-w.early)+1))]
    refine sum_congr rfl fun r _ => ?_
    unfold charge
    rw [scatter_charge _ _ (M-(w.marks-w.early))]
    · simp only [incoming,column_states]
    · intro x hx
      rw [incoming,column_states]
      exact outside T _ _ _ _ _ _ (by omega)
  · rw [coeff_zero]

#print axioms through_coeff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
