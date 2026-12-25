import Uniform2754ReplayTen
import Uniform2754LegacyRow1
import Uniform2754LegacyRow2
import Uniform2754LegacyRow3
import Uniform2754LegacyRow4
import Uniform2754LegacyRow5
import Uniform2754LegacyRow6
import Uniform2754LegacyRow7
import Uniform2754LegacyRow8
import Uniform2754LegacyRow9
import Uniform2754LegacyRow10
import Uniform2754LegacyRow11
import Uniform2754LegacyRow12
import Uniform2754LegacyRow13
import Uniform2754LegacyRow24
import Uniform2754LegacyRow25
import Uniform2754LegacyRow26
import Uniform2754LegacyRow27
import Uniform2754LegacyRow28
set_option autoImplicit false

/- The rows outside the ten replayed loads (loads 14 to 23) from their own Check modules only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
set_option maxRecDepth 25000

/-- Rows outside `use` are proved by the old (literal) route; `Uniform2754ReplayCore` (not on main) defines this. -/
def Legacy (use : Fin 28 → Bool) : Prop := ∀ i : Fin 28, use i = false →
  Reentry.SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i

theorem legacyTen : Legacy ten := by
  intro i hi
  fin_cases i
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
#print axioms legacyTen
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
