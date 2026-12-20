import Uniform2754IncompletePrefixAttach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {ι : Type}

theorem orderSum (S : Finset ι) (m : ℕ) (owners : ι → Finset (Fin q))
    (names : ι → List (Fin q)) (rate : Fin q → ℚ) (nn : ∀ a, 0 ≤ rate a)
    (order : ∀ i ∈ S, (owners i).card = m ∧
      ∃ σ : Equiv.Perm (Fin m), Uniform2754.HighSource.keys (owners i) σ = names i)
    (unique : ∀ i ∈ S, ∀ j ∈ S, names i = names j → i = j) :
    ∑ i ∈ S, ∏ a ∈ owners i, rate a ≤ orderedCost univ rate m := by
  have maps (i : ι) (hi : i ∈ S) : owners i ∈ univ.powersetCard m :=
    mem_powersetCard.mpr ⟨subset_univ _,(order i hi).1⟩
  rw [←sum_fiberwise_of_maps_to maps,orderedCost,subsetCost,mul_sum]
  refine sum_le_sum fun T _ => ?_
  let A := S.filter fun i => owners i = T
  have use (i : ι) (hi : i ∈ A) : ∃ σ : Equiv.Perm (Fin m), Uniform2754.HighSource.keys T σ = names i := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    rw [←e]
    exact (order i h).2
  choose! code spec using use
  have count : A.card ≤ m.factorial := by
    have inj : Set.InjOn code ↑A := by
      intro i hi j hj e
      apply unique i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      rw [←spec i hi,←spec j hj,e]
    have a := card_le_card_of_injOn code (fun _ _ => mem_univ _) inj
    rwa [card_univ,Fintype.card_perm,Fintype.card_fin] at a
  have eq (i : ι) (hi : i ∈ A) : (∏ a ∈ owners i, rate a) = ∏ a ∈ T, rate a := by
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (prod_nonneg fun _ _ => nn _)

#print axioms orderSum
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
