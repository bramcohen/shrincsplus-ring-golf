import Uniform2754HighSourceEnvelope
import Uniform2754HighSourceOrdered
import Uniform2754ChainRepairGapCoarse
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


namespace Forest
variable (k : Fin 3) (x : Ticket)

theorem hitsRoot {a : Bucket n} {M : Fin n → Mode 0}
    (h : history (fun i => track k x 0 (M i)) a) : directMiss k a x := by
  apply (noDirect k a x).mpr
  intro i o
  have g : track k x 0 (M i) (a i) := h i
  rcases e : M i with _|(_|⟨u,b⟩)
  · rw [e] at g; exact False.elim (g o)
  · rw [e] at g
    exact ⟨((firstChild k x (a i) (Event.turn (a i) 0) (Event.turn x 0)).mp (g.1 1 le_rfl)).2,g.2⟩
  exact Fin.elim0 u

theorem rootWeight (S : Finset (Fin n)) (a : Bucket n) (M : Fin n → Mode 0)
    (h : history (fun i => track k x 0 (M i)) a) :
    (∏ i∈S,HighSource.multiplier 0 (M i)) = ∏ i,HighSource.weight k S x i (a i) := by
  rw [←prod_subset (subset_univ S) (fun i _ m => by simp [HighSource.weight,m])]
  refine prod_congr rfl fun i m => ?_
  have g : track k x 0 (M i) (a i) := h i
  rcases e : M i with _|(_|⟨u,b⟩)
  · rw [e] at g
    have u : Event.owner k (a i)≠Event.owner k x := g
    simp [HighSource.multiplier,HighSource.weight,u]
  · rw [e] at g
    have u := sameOrigin k x (a i) _ g (by simp)
    simp [HighSource.multiplier,HighSource.weight,m,u]
  exact Fin.elim0 u

theorem oneRoot (S : Finset (Fin n)) (a : Bucket n) :
    (∑ M : Fin n → Mode 0,Masks.ind (history (fun i => track k x 0 (M i)) a) *
      ∏ i∈S,HighSource.multiplier 0 (M i)) ≤
    Masks.ind (directMiss k a x) * ∏ i,HighSource.weight k S x i (a i) := by
  by_cases h : ∃ M : Fin n → Mode 0,history (fun i => track k x 0 (M i)) a
  · obtain ⟨M,q⟩ := h
    rw [sum_eq_single M]
    · rw [rootWeight k x S a M q]
      simp [Masks.ind,q,hitsRoot k x q]
    · intro L _ hm
      have z : ¬history (fun i => track k x 0 (L i)) a := by
        intro p
        exact hm (funext fun i => trackUnique k x (a i) (p i) (q i))
      simp [Masks.ind,z]
    simp
  simp only [Masks.ind,not_exists.mp h,if_false,zero_mul,sum_const_zero]
  exact mul_nonneg (by split <;> norm_num) (prod_nonneg fun i _ =>
    by unfold HighSource.weight;split <;> norm_num)
#print axioms oneRoot
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

