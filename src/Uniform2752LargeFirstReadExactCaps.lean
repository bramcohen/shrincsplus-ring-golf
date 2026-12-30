import Uniform2752LargeFirstBooks
import Uniform2752InteriorBandSieveShortRef
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf)
open Small.FirstBooks

theorem book29_caps : capsOf 29 Q29.K = [289,405,637,1101,2029] := by
  decide +kernel

theorem book29_cap (k : ℕ) (hk : k < 5) :
    (capsOf 29 Q29.K).getD k 0 = C 29 (k+2) := by
  rw [book29_caps]
  interval_cases k <;> rfl

#print axioms book29_cap
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
