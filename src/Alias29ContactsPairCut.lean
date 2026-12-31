import Alias29ContactsPairReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
abbrev Tail (H : Type) := Bool → (H → Path) → Ranks H → ℚ
abbrev Fee (H : Type) := Bool → (H → Path) → ℚ
abbrev Bill (H : Type) := Bool → (H → Status) → ℚ
variable {H : Type} [Fintype H] [DecidableEq H] (w : Path) (a : H → Path)
structure Residual (b : ℕ) (T : Tail H) (F : Fee H) : Prop where
 positive : ∀ i a r, 0≤T i a r
 unchanged : ∀ i : Fin 11, i.val<b → ∀ e a z r, T e a (put i z r)=T e a r
 bound : ∀ i a, avg (T i a) ≤ F i a
variable {b : ℕ} (hb : b≤11) (i : Fin 11) (hi : i.val<b)
 (z : Row H i) (r : Ranks H) (incoming : Bool)
include hb hi in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
