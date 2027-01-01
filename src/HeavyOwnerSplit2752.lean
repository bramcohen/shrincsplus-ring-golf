import HeavyOwnerMass2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (x : Core k)

def supportSet (S : Finset (Fin q)) (i : Fin q) :=
  univ.filter fun a : Tape k => a.1.1 = x.1 ↔ i ∈ S

theorem product_set (S : Finset (Fin q)) :
    (univ.filter fun a => inside k x a = S) = Fintype.piFinset (supportSet k x S) := by
  ext a
  rw [mem_filter,Fintype.mem_piFinset,Finset.ext_iff]
  simp only [mem_univ,true_and,inside,mem_filter,supportSet]

def restricted (F : (Fin q → Tape k) → ℚ) (S : Finset (Fin q)) :=
  ∑ a ∈ Fintype.piFinset (supportSet k x S), (∏ i, μ k S i (a i)) * F a

theorem split_mean (F : (Fin q → Tape k) → ℚ) :
    avg F = ∑ S : Finset (Fin q), probSet k q S.card * restricted k x F S := by
  rw [avg,← sum_fiberwise_of_maps_to (fun a _ => mem_univ (inside k x a)),sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [product_set,restricted,mul_sum,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,mass_eq,one_div,div_eq_mul_inv,mul_comm]

theorem split_fixed (s : Source q) (j e : ℕ) (b : Bool) (l : Timeline)
    (n : Fin 5) (d : Fin n.val → ↥shifts) :
    fixedTarget k (trial s k j e b l) (endCount l) n d x =
      ∑ S ∈ univ.powersetCard (l 0).fromState.1.val,
        probSet k q S.card * restricted k x (billAt k s j e b l n d x) S := by
  rw [tape_eq]
  refine (split_mean k x (billAt k s j e b l n d x)).trans ?_
  symm
  apply sum_subset (subset_univ _)
  intro S _ bad
  rw [restricted]
  refine mul_eq_zero.mpr (.inr ?_)
  apply sum_eq_zero
  intro a ha
  rw [← product_set] at ha
  have ne : (inside k x a).card ≠ (l 0).fromState.1.val := by
    rw [(mem_filter.mp ha).2]
    exact fun eq => bad (mem_powersetCard.mpr ⟨subset_univ _,eq⟩)
  rw [outside k s j e b l n d x a (.inl ne),mul_zero]

end Target.Owners

#print axioms Target.Owners.product_set
#print axioms Target.Owners.split_mean
#print axioms Target.Owners.split_fixed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
