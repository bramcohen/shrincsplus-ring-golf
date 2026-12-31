import Uniform2754TransportBottomDriverScreen
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
structure Scenario where
 K : Type
 A : Type
 sz : Sizes
 w : Layout K
 a : K → Accepted
 u : Setup K A
 draw : Layout.Output K → Label → Menu.Extra
 s : Service sz (K × Coord)
 pg : Raw sz Bool
namespace Scenario
variable (z : Scenario) (d : Tape n) (j : ℕ)
def localStep := screen z.w z.a z.u z.draw z.s z.pg d j
end Scenario
variable {I : Type} [Fintype I] (μ : Law I)
def paired (n : ℕ) : Law (I × Tape n) :=
 ⟨fun p => μ.1 p.1 * (fair n).1 p.2,
   fun p => mul_nonneg (μ.2 _) ((fair n).2 _),by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,(fair n).3,mul_one,μ.3]⟩
variable (z : I → Scenario)
end
end Uniform2754.Compiler.Tape
