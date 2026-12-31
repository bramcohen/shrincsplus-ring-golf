import Close
import Mathlib.Data.Nat.Choose.Sum
import PoolCharge
namespace Short2755.Primary.Flex
open Windows Coverage Credit
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def ratio : ℚ := 45/100
def available (w : Row) : ℚ := match w.cap with
 | 1024 => 284686/10^7
 | 611382492 => 285225/10^7
 | 2056437386 => 286562/10^7
 | 5333738689 => 289928/10^7
 | 12148001999 => 297452/10^7
 | 23265933138 => 307859/10^7
 | 39128479546 => 323456/10^7
 | 55336026449 => 340356/10^7
 | 71761947897 => 358539/10^7
 | _ => 0
def active (w : Row) := available w * (part true w).m
def inactive := Shared.inactive
def t (w : Row) : Inputs := { Shared.t w with
  m := max ((part false w).m + ratio * (part true w).m)
    (base - d .equal + (active w + inactive w)) }
def payAll := Shared.payAll
end Short2755.Primary.Flex
