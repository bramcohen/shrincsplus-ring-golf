import Alias29WaveExcess
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {p : Tapes H} {f : FrameOf} {q z t J : ℕ}
def threshold (q z t J : ℕ) := 512-residual q z t 10 512-q*2^(9-J)
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
