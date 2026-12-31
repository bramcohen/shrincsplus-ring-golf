import Uniform2754CallsLocal
namespace Uniform2754.Calls.Wire
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 440000
variable {w : Width} {p : Place} {x : Draw → Bases} {r : Draw → Request}
 {mass : Draw → ℝ} {visit : Draw → Visit w} {fail : Draw → Bool}
structure History (w : Width) (p : Place) (x : Draw → Bases) (r : Draw → Request)
  (mass : Draw → ℝ) (visit : Draw → Visit w) (fail : Draw → Bool) : Prop where
 nonneg : ∀ h, 0 ≤ mass h
 stable : Outside w p mass
 base : Outside w p x
 request : Outside w p r
 work : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h →
  (visit h).work ≤ (examined w p (x h) (r h) h).work
 loss : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h →
  fail h → rejected w p (x h) (r h) h
variable (c : History w p x r mass visit fail)
include c in
include c in
end
end Uniform2754.Calls.Wire
