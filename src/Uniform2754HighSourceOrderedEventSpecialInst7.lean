import Uniform2754HighSourceOrderedEventSpecialRows
/-!
Row instance of the special-side number check, row u16_q1_wide.  DRAFT, UNTESTED (not built).  No `sorry`.
`okSpec (2^400) (2^3000) 16 1 false` by kernel decision (scale 2^400 for the table, 2^3000 for the lower bounds of F that give a and b).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem okSpec_u16_q1_wide : okSpec (2 ^ 400) (2 ^ 3000) 16 1 false := by decide +kernel

#print axioms okSpec_u16_q1_wide
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
