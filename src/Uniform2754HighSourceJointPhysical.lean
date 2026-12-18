import Uniform2754HighSourceJointRole
import Uniform2754HighSourceJointTable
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
def Prefix.weights (d : ℕ) (r : Site) : Weights :=
  (unitRate k t d r s.a P.A,unitRate k t d r 1 P.B,unitRate k t d r (s.b+1) P.C)

structure Role (d : ℕ) (r : Site) : Prop where
  lo : 2≤d
  hi : t+d≤44
  aim : d≤9 → aimed (orient f.reverse f.site.val r.val d) d
  freeA : stableUntil k (t+s.a) (t+d) P.A
  freeB : stableUntil k (t+1) (t+d) P.B
  freeC : stableUntil k (t+(s.b+1)) (t+d) P.C

def limits (d : ℕ) (r : Site) (x : Weights) :=
    probability (pin k t d r P.A) ≤ probability P.A * (x.1 / (2048:ℚ)) ∧
    probability (pin k t d r P.B) ≤ probability P.B * (x.2.1 / (2048:ℚ)) ∧
    probability (pin k t d r P.C) ≤ probability P.C * (x.2.2 / (2048:ℚ))

theorem single {d : ℕ} {r : Site} (q : Role P d r) :
    limits P d r (P.weights d r) ∧
    allowed s d (orient f.reverse f.site.val r.val d) (P.weights d r) := by
  simp only [limits,Prefix.weights]
  refine ⟨⟨mass k t d r q.hi P.A q.freeA,mass k t d r q.hi P.B q.freeB,
    mass k t d r q.hi P.C q.freeC⟩,?_⟩
  have l := q.lo
  have a : s.a≤1 := by cases s <;> decide
  have b : s.b≤1 := by cases s <;> decide
  have hA := rateSupport k t d r f (j:=s.a) (z:=1024) P.A (a.trans (Nat.le_trans (by decide : 1≤2) l)) P.atA
  have hB := rateSupport k t d r f (j:=1) (z:=1025) P.B (Nat.le_trans (by decide : 1≤2) l) P.atB
  have hC := rateSupport k t d r f (j:=s.b+1) (z:=2*(1024+size s.b)) P.C
    ((Nat.succ_le_succ b).trans l) P.atC
  rw [show d-(s.b+1)=d-s.b-1 by omega] at hC
  have out := qualify s d (orient f.reverse f.site.val r.val d) (unitRate k t d r s.a P.A,unitRate k t d r 1 P.B,unitRate k t d r (s.b+1) P.C) l q.aim
  simp only at out
  exact out hA hB hC
#print axioms single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
