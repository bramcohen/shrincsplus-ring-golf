import Uniform2754TransportBottomDriverSpare
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Action
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (E : K × Coord → Finset Label)
 (act : Action (K × Coord)) (x : K × Coord → Label)
structure Pair where
 input : ℚ
 output : ℚ
 ni : 0 ≤ input
 no : 0 ≤ output
 cap : input ≤ f
 joint : input + output ≤ c
variable {n : ℕ} (p : Fin n → Action (K × Coord)) (fallback : Fin n → Pair)
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Action
