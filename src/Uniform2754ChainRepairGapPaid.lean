import Uniform2754ChainRepairGapRate
import Uniform2754ChainRepairGapRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges
variable {xs : Demand n}
theorem Regular.pair (r : Regular xs) {a} (m : a∈repeatedSet xs) :
    charge (home xs a) ≤ edge (home xs a) * aliasFee (here xs a) := by
  obtain ⟨f,p,t,e⟩ := r.valid
  obtain ⟨u,w,lt⟩ := lateSpec m
  obtain ⟨b,g,_⟩ := headSpec a (mem_filter.mp m).1
  have h := (e _ b).2
  have v := (e _ u).2
  rw [g] at h
  rw [w] at v
  exact clip h v lt (Nat.le_of_lt_succ (e _ u).1)

theorem Regular.reuseBound (r : Regular xs) :
    (1/2:ℚ)^extraBits xs ≤ (∏ a∈owners xs,edge (home xs a)) * ∏ z∈seen xs,aliasFee z := by
  unfold extraBits seen
  rw [←prod_pow_eq_pow_sum,prod_image r.inj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (prod_le_prod_of_subset_of_one_le (show repeatedSet xs ⊆ owners xs from filter_subset _ _)
      (fun a _ => le_trans (by norm_num) (edgePos (home xs a))) (fun a _ _ => edgePos _))
    (prod_nonneg fun _ _ => aliasNN _))
  rw [←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => by positivity) (fun _ h => r.pair h)
#print axioms Regular.reuseBound
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

