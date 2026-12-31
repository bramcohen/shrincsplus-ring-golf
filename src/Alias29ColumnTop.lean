import Alias29ColumnOrbit
namespace Short2755.Primary.RootGame.Alias29.Column.Top
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
abbrev Right := Fin Alt131.radix
variable {J : Type} [DecidableEq J]
structure Side (J : Type) where
 warm : List J
 forced : ℕ → List J
 candidates : ℕ → List J
structure Plan (J : Type) where
 left : Side J
 right : Side Right
 fuel : ℕ
end
end Short2755.Primary.RootGame.Alias29.Column.Top
