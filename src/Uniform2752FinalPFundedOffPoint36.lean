import Uniform2752FinalPFundedOffPoint
import Uniform2752FinalPFundedOffPointG

/-! Statement and proofs; built by the lead before landing.

`validAtOff_point2752_36 : FundedOff.ValidAtOff point2752 Dpt Fpt36 19573 21150 1150 40000` at the 2,752 scan point `point2752`
(K = 5713, `P.h = 197`), with `Fpt36 := fun _ => 36/100` (`L = 19573`, `cap = 21150`, `heavy = 1150`, `lin = 40000`).

Adapted from Uniform2752FinalPFundedOffPoint (`validAtOff_point2752`); changes: (1) `Fpt` (28/100) is replaced by `Fpt36` (36/100);
(2) `cap = 21423 -> 21150`, `heavy = 1850 -> 1150`; (3) the bridge `valid_of_rowOk` is replaced by the generic
`valid_of_rowOkG cap heavy lin Lw` of Uniform2752FinalPFundedOffPointG and the row theorems `rowOk_X` by `rowOkG_X`;
`Dpt`, `Dpt_X` are reused unchanged (offsets unchanged); the nine-case proof is otherwise identical.

Why: the repaired column totals 6,991.69, above 5,480.44 = 0.28 * 19573, so F must rise: F = 36/100 gives F*L = 7046.28; cap 21150
and heavy 1150 keep the pool.

Numeric truth: claimed by primary (all nine rows pass, tightH margin +66.07); NOT verified by me. A failing row would be a finding,
not an error in a statement. If no row fails the instance is a closed literal.

Named hypotheses: none. Joint satisfiability: the statement is a closed literal, proved from the nine closed row theorems of PointG. -/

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
