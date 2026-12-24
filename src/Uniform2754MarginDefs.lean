import Mathlib.Tactic.Ring
set_option autoImplicit false

/- The three plain constants of the margin calculation, in a module of their own so
   that users of them do not import the checked tables. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
noncomputable section
def scale : ℚ := 4379 / 4002
def pad : ℚ := 99998 / 10^10
def dust : ℚ := scale * (2 / 10^10)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
