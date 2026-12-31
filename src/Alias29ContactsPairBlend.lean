import Alias29ContactsPairUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
 {f : Fin 4 → Bool} {g : H → Status} {m : Mask}
def tagOf (m : Mask) (r : H → Choice) : ℕ :=
 if m.Nonempty then 2 else if has r 2 then 1 else 0
def blend (m : Mask) (p q : ℚ) (F : ℕ → ℚ) :=
 if m.Nonempty then (p+q)/8 * F 2 else q * F 0 + (p-q)/2 * F 1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
