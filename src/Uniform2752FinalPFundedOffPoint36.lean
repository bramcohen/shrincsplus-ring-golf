import Uniform2752FinalPFundedOffPoint
import Uniform2752FinalPFundedOffPointG
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointG
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
def Fpt36 (_ : Row) : ℚ := 36/100
theorem Fpt36_eq (w : Row) : Fpt36 w = 36/100 := rfl
theorem validAtOff_point2752_36 :
  Alias29.Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fpt36 19573 21150 1150 40000 := by
 intro w r h
 simp only [AllRows.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_G, Fpt36_eq]; exact rowOkG_G)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_H, Fpt36_eq]; exact rowOkG_H)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_I, Fpt36_eq]; exact rowOkG_I)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_J, Fpt36_eq]; exact rowOkG_J)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_K, Fpt36_eq]; exact rowOkG_K)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_L, Fpt36_eq]; exact rowOkG_L)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_M, Fpt36_eq]; exact rowOkG_M)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_N, Fpt36_eq]; exact rowOkG_N)
 · exact valid_of_rowOkG 21150 1150 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_O, Fpt36_eq]; exact rowOkG_O)
#print axioms Fpt36_eq
#print axioms validAtOff_point2752_36
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
