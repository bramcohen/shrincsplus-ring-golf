import Uniform2752ReplayCore
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754FinalRouteType`.  The route tags 4921/5119/5299 are 2,754 byte-sheet numbers:
here the tag is the index `t` of a 2,752 route (parameter), and the three route constructors carry their size and
row obligations (loads 19, 16, 18, 15 as in the original) with the tag chosen by the caller.  Nothing invented. -/
namespace Short2755.Primary.RootGame.Alias29.External
namespace Final2752
open Reentry Reentry.Policy.Replay2752

variable (F : FullSheet)

inductive Route : ℚ → ℚ → ℚ → ℚ → Prop where
  | current (cur nxt fb : ℚ) : Route cur nxt fb cur
  | next (cur nxt fb : ℚ) (s : Reentry.Policy.SizeBundle 19) (v : rowOK F 18) : Route cur nxt fb nxt
  | fallback (cur nxt fb : ℚ) (s16 : Reentry.Policy.SizeBundle 16) (v16 : rowOK F 15)
      (s19 : Reentry.Policy.SizeBundle 19) (v19 : rowOK F 18) : Route cur nxt fb fb

end Final2752
end Short2755.Primary.RootGame.Alias29.External
