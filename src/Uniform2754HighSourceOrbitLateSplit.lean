import Uniform2754HighSourceOrbitLatePlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false
variable {n : ℕ}
abbrev Labels (n : ℕ) := Option (Fin n)
def pairDraw (n : ℕ) : (Labels n → Ticket) ≃ Bucket n × Ticket where
 toFun x := (fun j => x (some j),x none)
 invFun b a := a.elim b.2 b.1
 left_inv x := by funext a;cases a <;> rfl
 right_inv x := by rfl
structure LateLine (n d available : ℕ) where
 p : Labels n → Ticket → Path
 H : Labels n → Ticket → Prop
 pool : Finset (Labels n)
 law : ∀ j ∈ pool,LateLaw (p j) (H j)
 size : pool.card=available
 plan : LatePlan (Labels n) d
variable (u : Joint.Query) (a d : ℕ)
structure Split (n : ℕ) (u : Joint.Query) (a d : ℕ) where
 count : ℕ
 lines : Fin count → LateLine n d (u.total-a)
variable (S : Split n u a d)
def withLate (x : Labels n → Ticket) :=
 ∑ j,lateSum (S.lines j).p (S.lines j).H (S.lines j).pool d (S.lines j).plan x
def beforeLate (x : Labels n → Ticket) :=
 ∑ j,poolMask (S.lines j).H x
def onSection (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ) (x : Labels n → Ticket) :=
 if (pairDraw n x).1 ∈ D then F (pairDraw n x).1 (pairDraw n x).2 else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
