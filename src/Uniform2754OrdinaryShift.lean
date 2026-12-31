import Uniform2754OrdinaryTwoFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Contacts.Wave Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {t q z : ℕ} {a : H}
def fee (i : ℕ) (x : ℤ) :=
 let d := size (10-i-1)
 (min 768 ((2*x+1)*d) - max 512 ((2*x-1)*d)).toNat
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
