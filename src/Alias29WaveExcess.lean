import Alias29WaveVacancies
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {q z t h w i : ℕ} {x : ℤ} {a : H}
def amount (w h i : ℕ) (x : ℤ) :=
 let d := size (h-i-1)
 (min (w:ℤ) ((2*x+1)*d) - max 0 ((2*x-1)*d)).toNat
def residual (q z t h w : ℕ) := if t+h=46 then 0 else window q z (46-(t+h)) w
theorem widthLimit (w h i : ℕ) (x : ℤ) (hi : i<h) :
  amount w h i x ≤ 2^(h-i) := by
 unfold amount
 dsimp only
 conv_rhs => rw [show h-i=(h-i-1)+1 by omega,pow_succ]
 have e : size (h-i-1)=((2^(h-i-1):ℕ):ℤ) := by simp [size]
 rw [Int.add_mul,Int.sub_mul,Int.one_mul,e]
 omega
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
