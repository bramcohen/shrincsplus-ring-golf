import Alias29ExternalTotal
import Guard
import Bucket
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
abbrev cols := Alt131.Bucket.N
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
local instance : NeZero cols := ⟨by decide +kernel⟩
abbrev Label := Fin 524288 × Fin cols
variable {J : Type} [Fintype J]
abbrev Table (J : Type) := J → Label
structure View (J : Type) where
 low : J → Fin 524288
 equal : J → J → Bool
omit [Fintype J] in
structure Policy (J : Type) where
 choose : View J → Option (J × Fin Alt131.radix)
 matched : ∀ v i y, choose v = some (i,y) → (v.low i).val = y.val % 524288
variable (p : Policy J) (reward : Table J → ℚ)
end
end Short2755.Primary.RootGame.Alias29.Column
