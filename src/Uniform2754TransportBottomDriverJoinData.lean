import Uniform2754TransportBottomDriverScenario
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
variable {I : Type} [Fintype I] (μ : Law I) (z : I → Scenario) (x : ℚ)
namespace Scenario
variable (w : Scenario) (d : Tape n)
def clean (j : ℕ) := survival w.w w.a w.u w.draw w.s w.pg (gate w.w) d j
end Scenario
structure ExternalData (n : ℕ) where
 fee : ℕ → I × Tape n → ℚ
 survive : ℕ → I × Tape n → ℚ
 first : ∀ d, fee 0 d = 0
 clear : ∀ d, survive 0 d = 1
 interval : ∀ i d, 0 ≤ survive i d ∧ survive i d ≤ 1
 monotone : ∀ i d, survive (i+1) d ≤ survive i d
 stable : ∀ i : Fin n, ∀ k d v, survive i.val (k,Function.update d i v) = survive i.val (k,d)
 input : Fin n → I × Tape n → ℚ
 output : Fin n → I × Tape n → ℚ
 disjoint : ∀ i d, (z d.1).localStep d.2 i.val → input i d = 0 ∧ output i d = 0
 low : ∀ i d, input i d ≤ floorQ
 joint : ∀ i d, input i d + output i d ≤ x
 account : ∀ i : Fin n, (paired μ n).ev (fee (i.val+1)) - (paired μ n).ev (fee i.val) ≤
  (paired μ n).ev (input i)
 drop : ∀ i : Fin n, (paired μ n).ev (fun d =>
  (z d.1).clean d.2 i.val * (survive i.val d - survive (i.val+1) d)) ≤
  (paired μ n).ev (fun d => (z d.1).clean d.2 i.val * survive i.val d * output i d)
variable (e : ExternalData μ z x n)
end
end Uniform2754.Compiler.Tape
