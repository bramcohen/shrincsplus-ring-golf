import Uniform2752InteriorJointVectorFold

/-! JointRankProduct2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Uniform2752InteriorBandCore.Exact (Atom)
variable (a : Bucket q) (r : Ticket)

theorem rankProduct
    (xs : ∀ b : Fin 11, List (BlockNames k a r (4*b.val)))
    (nd : ∀ b, (xs b).Nodup) (full : ∀ b u, u ∈ xs b)
    (F : Fin 11 → Atom → ℚ) :
    avg (fun v : Fin q → Vector11 => avg (fun w : Vector11 =>
      ∏ b : Fin 11, dayMass k a r b *
        F b (blockAtom k (fun i => rerank k (a i) (v i)) (rerank k r w) b))) =
      ∏ b : Fin 11, avg (fun y : BlockNames k a r (4*b.val) → Digit b =>
        avg (fun t => vectorTest k a r b (xs b) (F b) t y)) := by
  refine Eq.trans ?_ (blockAverage k a r (fun b => vectorTest k a r b (xs b) (F b)))
  apply congrArg avg
  funext v
  apply congrArg avg
  funext w
  exact prod_congr rfl fun b _ =>
    (vectorTestEq k a r v w b (xs b) (nd b) (full b) (F b)).symm

#print axioms rankProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
