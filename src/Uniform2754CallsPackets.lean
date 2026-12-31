import Uniform2754CallsPrior
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 360000
abbrev Table := Packet → Ans
def packets (h : Draw) : Table := h ∘ physical
variable {A B : Type} {w v : Width} {p q : Place}
def Unread (w : Width) (p : Place) (f : Table → A) : Prop :=
 ∀ a b, (∀ k, ¬ searchAt w p (physical k) → a k = b k) → f a = f b
variable {x : Table → Bases} {r : Table → Request} {mass : Table → ℝ}
 {visit : Table → Visit w} {fail : Table → Bool}
end
end Uniform2754.Calls.Wire
