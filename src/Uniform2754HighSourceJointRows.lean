import Uniform2754HighSourceJointAssignments
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Finset
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 14000
structure Choices (s : Shape) (f : FrameOf) (k : Fin 3) (t lag : ℕ) (e : Weights) where
 P : Prefix s f k t
 past : keeps P
 count : ℕ
 w : Fin count → ℚ
 nn : ∀ a, 0 ≤ w a
 L : Fin count → Fin 3 → Plan t
 A : Fin count → (Fin 3 → Option Trace) → Prop
 windows : ∀ a (u : Fin 3), suitable P lag e.1 e.2.1 e.2.2 u.val (L a u).stop
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
