import Alias29WaveVacancies
import Alias29WaveNumbers
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Reentry.Cover
set_option maxHeartbeats 25000000
set_option maxRecDepth 25000
def allowance (a n : ℕ) := a / 2048^n % 2048
def pass (q z a : ℕ) (n : Fin 34) :=
 let w := allowance a n.val + 1
 window q z (n.val+1) w < w
instance (q z a : ℕ) (n : Fin 34) : Decidable (pass q z a n) := by unfold pass;dsimp;infer_instance
structure Forecast (q z a : ℕ) : Prop where
 limits : valid q z
 reach : ∀ n : Fin 34, pass q z a n
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {q z a t : ℕ} {y g : ℤ}
def gaps28 : ℕ := 676710688979967469373075233766816694978485764515178660111966965741324672124168988455691884701250397250464571420
theorem forecast28 : Forecast 28 cap28 gaps28 := ⟨valid28,by decide +kernel⟩
#print axioms forecast28
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
