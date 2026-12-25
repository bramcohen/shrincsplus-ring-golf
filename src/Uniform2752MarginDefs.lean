import Mathlib.Tactic.Ring
set_option autoImplicit false

/- 2,752 version of Uniform2754MarginDefs.  The 2,754 constants scale = 4379/4002, pad = 99998/10^10 are the sheet's;
they are the fields of `Margin`, and `dust` keeps its definition (scale * 2/10^10).  The sheet `Ledger2752.Sheet`
(Uniform2752LedgerCore) carries the same two numbers (`scale`, `pad`); `Margin.ofSheet` is not defined here to keep this
file free of imports. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2752
noncomputable section
structure Margin where
  scale : ℚ
  pad : ℚ

def Margin.dust (M : Margin) : ℚ := M.scale * (2 / 10^10)

theorem Margin.dust_nonneg (M : Margin) (h : 0 ≤ M.scale) : 0 ≤ M.dust := by
  unfold Margin.dust
  positivity

#print axioms Margin.dust_nonneg
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2752
