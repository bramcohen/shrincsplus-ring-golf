import Uniform2754CompleteDensity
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

namespace Coins.Density

variable {s n : ℕ}

def keys (s : ℕ) (x : Fin n → Seed) : Fin n → Key s := key s ∘ x

theorem byKeys (S : Fin n → Finset Seed) (F : (Fin n → Seed) → ℚ)
    (same : ∀ x y, keys s x = keys s y → F x = F y) :
    (∑ x ∈ Fintype.piFinset S, F x) =
      ∑ z : Fin n → Key s, (∏ i, ((fiber (S i) (z i)).card : ℚ)) *
        F (fun i => restore (z i) (fun _ => false)) := by
  rw [← sum_fiberwise_of_maps_to (fun x (_ : x ∈ Fintype.piFinset S) => mem_univ (keys s x)) F]
  apply sum_congr rfl
  intro z _
  have eq : ((Fintype.piFinset S).filter fun x => keys s x = z) =
      Fintype.piFinset (fun i => fiber (S i) (z i)) := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,fiber]
    exact ⟨fun e i => ⟨e.1 i,congrFun e.2 i⟩,fun e => ⟨fun i => (e i).1,funext fun i => (e i).2⟩⟩
  rw [eq]
  trans ∑ _x ∈ Fintype.piFinset (fun i => fiber (S i) (z i)),
    F (fun i => restore (z i) (fun _ => false))
  · refine sum_congr rfl fun x hx => same _ _ ?_
    funext i
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2.trans (keyRestore (z i) _).symm
  rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]

/-- Only coordinates in A are enlarged. A fresh lane which never has
a charge stays with its original exact cardinality. -/
def expand (S : Fin n → Finset Seed) (A : Finset (Fin n)) (i : Fin n) :=
  if i ∈ A then univ else S i

def bounded (s : ℕ) (S : Finset Seed) (d : ℚ) :=
  ∀ z : Key s, ((fiber S z).card : ℚ) ≤ d * 2^s

theorem enlarge (h : s ≤ 46) (S : Fin n → Finset Seed) (A : Finset (Fin n))
    (d : Fin n → ℚ) (bound : ∀ i ∈ A, bounded s (S i) (d i))
    (F : (Fin n → Seed) → ℚ) (nn : ∀ x, 0 ≤ F x)
    (same : ∀ x y, keys s x = keys s y → F x = F y) :
    (∑ x ∈ Fintype.piFinset S, F x) ≤
      (∏ i ∈ A, d i) * ∑ x ∈ Fintype.piFinset (expand S A), F x := by
  rw [byKeys S F same,byKeys _ F same,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  have e : (∏ i ∈ A, d i) = ∏ i, if i ∈ A then d i else 1 := by
    rw [←prod_filter,filter_mem_eq_inter,univ_inter]
  rw [e,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro i _
  by_cases m : i ∈ A
  · rw [if_pos m,expand,if_pos m,fullFiber h,Nat.cast_pow,Nat.cast_ofNat]
    exact bound i m _
  rw [if_neg m,expand,if_neg m,one_mul]

#print axioms enlarge
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
