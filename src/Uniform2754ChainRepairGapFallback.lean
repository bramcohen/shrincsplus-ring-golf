import Uniform2754ChainRepairGapRanked
import Uniform2754ChainRepairGapResample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
namespace Single
variable {k : Fin 3} {n b : ℕ} {z : Core k} {T : Tail (Fin n)} {Y : Bill (Fin n)}

def loose (b : ℕ) (z : Core k) (T : Tail (Fin n)) (Y : Bill (Fin n)) : Bill (Fin n) :=
  fun e g => if Limit4 b g then Y e g else
    ∑ a : Fin n → Core k,∑ r,entered (routeOf k z) b T b r e (routeOf k ∘ a)

theorem rankLoose (lo : ∀ e a r,0 ≤ T e a r)
    (hi : ∀ e g,Limit4 b g → 0 ≤ Y e g)
    (pass : ∀ (r : Ranks (Fin n)) (e : Bool) (S A : Fin n → Finset (Core k)) (M : Fin n → ℚ) (g : Fin n → Status), Limit4 b g →
      (∀ a, Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b (M a) (g a)) →
      ∑ x∈Fintype.piFinset S,entered (routeOf k z) b T b r e (routeOf k ∘ x) ≤ (∏ a,M a)*Y e g) :
    Ranked k z b T (loose b z T Y) := by
  have pos (x : Fin n → Core k) (e : Bool) (r : Ranks (Fin n)) :=
    enteredPos (routeOf k z) b lo b r e (routeOf k ∘ x)
  refine ⟨lo,?_,?_⟩
  · intro e g
    unfold loose
    split
    · exact hi _ _ (by assumption)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos ..
  intro r e S A M g u
  unfold loose
  split
  · exact pass r e S A M g (by assumption) u
  let V := ∑ a : Fin n → Core k,∑ t,entered (routeOf k z) b T b t e (routeOf k ∘ a)
  have nn : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos ..
  have mass (a) : ((S a).card:ℚ) ≤ M a := totalHistory (widthOK k) z.1.isLt (u a).carry.exact
  refine le_trans (b := ∑ _x∈Fintype.piFinset S,V) (sum_le_sum fun x _ => ?_) ?_
  · refine (single_le_sum (f:=fun t => entered (routeOf k z) b T b t e (routeOf k ∘ x))
      (fun _ _ => pos ..) (mem_univ r)).trans ?_
    exact single_le_sum (f:=fun a => ∑ t,entered (routeOf k z) b T b t e (routeOf k ∘ a))
      (fun _ _ => sum_nonneg fun _ _ => pos ..) (mem_univ x)
  rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun a _ => mass a)) nn
#print axioms rankLoose
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
