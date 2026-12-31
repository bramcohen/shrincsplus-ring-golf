import HeavyEarlyFinal2752
import HeavyFortyTable2752

namespace HeavyCuts2752
open Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open LargePort
set_option autoImplicit false

def cuts : List (List ℕ) := [
  [110,112,114,115,117,119,121,123,124,126,128,130,132,134,137,139,141],
  [109,111,112,114,115,117,119,120,122,124,126,128,129,131,133,135,137],
  [114,116,117,119,120,122,123,125,127,129,130,132,134,136,138,140,142]]

def cutAt (k : Fin 3) (u : Fin 17) : ℕ := (cuts.getD k.val []).getD u.val 0

def cell (k : Fin 3) (u : Fin 17) (t : Fin 8) : Prop :=
  RouteDigits.pairedTicks Packed.bare k (u.val+29) ⟨t.val+36,by omega⟩ (cutAt k u) ≤
    dateCap k (u.val+29) (t.val+36)

end HeavyCuts2752
