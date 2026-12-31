import Uniform2754HighSourceJointEarly
import Uniform2754HighSourceRatesJoint
import Uniform2754HighSourceCoefficient
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
structure Prefix (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ) where
 A : Ticket → Prop
 B : Ticket → Prop
 C : Ticket → Prop
 atA : ∀ x, A x → f.atSite s.a ((Event.path k x).site (t+s.a)) 1024
 atB : ∀ x, B x → f.atSite 1 ((Event.path k x).site (t+1)) 1025
 atC : ∀ x, C x → f.atSite (s.b+1) ((Event.path k x).site (t+(s.b+1))) (2*(1024+size s.b))
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
structure Role (d : ℕ) (r : Site) : Prop where
 lo : 2≤d
 hi : t+d≤44
 aim : d≤9 → aimed (orient f.reverse f.site.val r.val d) d
 freeA : stableUntil k (t+s.a) (t+d) P.A
 freeB : stableUntil k (t+1) (t+d) P.B
 freeC : stableUntil k (t+(s.b+1)) (t+d) P.C
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
