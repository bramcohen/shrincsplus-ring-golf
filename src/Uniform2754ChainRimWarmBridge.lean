import Uniform2754ChainRimWarmCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm
open Contacts Paired
theorem unitBound (v : Status) : units v ≤ endUnits v := by
  cases v with
  | pending | centered => exact le_rfl
  | released a i r m => simp only [units,endUnits]; split_ifs <;> decide
theorem discount (v : Status) (e : Bool) : basicWeight v 1 e ≤ Flex.basicWeight v 1 e := by
  cases e with
  | false => exact le_rfl
  | true =>
    simp only [basicWeight,Flex.basicWeight,if_true,assigned,Flex.assigned,one_mul]
    split
    · exact le_rfl
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (unitBound _)) (by norm_num)

