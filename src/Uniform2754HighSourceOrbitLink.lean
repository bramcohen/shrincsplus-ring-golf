import Uniform2754HighSourceOrbitTrail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false
attribute [local instance] trails
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (C : Choices s f k t lag e)

def accepts (j : Fin C.count) (x : Bucket 3) :=
   C.A j (fun i => Return.fresh (C.L j i) (x i))

theorem distribute {I : Type} [Fintype I] (cap : I → ℚ)
    (line : I → Fin C.count → Bucket 3 → Prop)
    (matchLine : ∀ j x,accepts C j x → ∃ u,line u j x)
    (bill : ∀ u,∑ j,C.w j*probability (line u j) ≤ cap u) :
    futureSum C ≤ ∑ u,cap u := by
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun u _ => bill u))
  conv_rhs => rw [sum_comm]
  unfold futureSum
  apply sum_le_sum
  intro j _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (C.nn j)
  unfold continuationFee probability
  rw [←avgSeries]
  apply avgMono
  intro x
  by_cases p : accepts C j x
  · obtain ⟨u,q⟩ := matchLine j x p
    have z := single_le_sum (s:=univ) (f:=fun u => Masks.ind (line u j x))
      (fun _ _ => indPos _) (mem_univ u)
    exact le_trans (le_of_eq (by unfold accepts at p;simp [Masks.ind,p,q])) z
  unfold accepts at p
  exact le_trans (le_of_eq (by simp [Masks.ind,p])) (sum_nonneg fun _ _ => indPos _)

variable (L : List Rolling.Step) (H c a d : ℕ)
abbrev Wire (e : Weights) := Posting H c a d e × Trail L
def valueWire (w : Wire L H c a d e) :=
    trailCost seed35 L (landing H c a d e w.1) w.2

theorem link
    (line : Wire L H c a d e → Fin C.count → Bucket 3 → Prop)
    (matchLine : ∀ j x,accepts C j x → ∃ u,line u j x)
    (bill : ∀ w,∑ j,C.w j*probability (line w j) ≤ valueWire L H c a d w) :
    futureSum C ≤ shifted (dualGrid L H c) wholeGrant a d e := by
  refine le_trans (distribute C _ line matchLine bill) (le_of_eq ?_)
  rw [landingTotal,Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => trailSum seed35 L (landing H c a d e u)
#print axioms link
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
