import Alias29WaveWitness
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
variable {H : Type} {p : Tapes H} {f : FrameOf} {q z t J i : ℕ} {a : H} {x : ℤ}
def longGoal (q z t J : ℕ) :=
 512-(residual q z t 11 1024+1)/2-q*2^(9-J)
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
