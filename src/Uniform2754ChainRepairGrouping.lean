import Uniform2754ChainRepairPopulation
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


namespace Coins
theorem weightZero {H : Type} (J g : ℕ) (xs : Row H) : 0 ≤ Wide.Repair.weight J g xs := by
  induction xs generalizing g with
  | nil => simp [Wide.Repair.weight]
  | cons t xs ih =>
    obtain ⟨i,t⟩ := t
    rw [Wide.Repair.weight]; split
    · exact zero_le_one
    exact mul_nonneg (le_min zero_le_one (by positivity)) (ih _)

theorem quoteZero {H : Type} (s q z a : ℕ) (ys : Offer H) : 0 ≤ Wide.Repair.quote s q z a ys := by
  induction ys generalizing a with
  | nil => simp [Wide.Repair.quote]
  | cons x ys ih =>
    cases x with
    | nil => rw [Wide.Repair.quote];exact ih _
    | cons p x =>
      obtain ⟨i,t⟩ := p
      rw [Wide.Repair.quote]
      exact mul_nonneg (weightZero _ _ _) (ih _)

theorem Roles.nonneg (c : Roles n) (q z B : ℕ) : 0 ≤ c.fee q z B :=
  mul_nonneg (by split; exact quoteZero _ _ _ _ _;exact zero_le_one) (quoteZero _ _ _ _ _)

theorem fiberSum {P X : Type} [DecidableEq P] (R : Finset P) (D : Finset (P × X))
    (f : P → ℚ) (zero : ∀ p, 0 ≤ f p) (S : P → Finset X)
    (good : ∀ d∈D,d.1∈R ∧ d.2∈S d.1) :
    (∑ d∈D,f d.1) ≤ ∑ p∈R,(S p).card * f p := by
  rw [←sum_fiberwise_of_maps_to (show ∀ d∈D,Prod.fst d∈R from fun d h => (good d h).1)]
  refine sum_le_sum fun p _ => ?_
  have card : (D.filter fun d => d.1=p).card ≤ (S p).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro d h
      obtain ⟨u,rfl⟩ := mem_filter.mp h
      exact (good _ u).2
    intro a u b v h
    exact Prod.ext ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm) h
  calc
    _ = ∑ _d∈D.filter (fun d => d.1=p),f p :=
        sum_congr rfl fun d h => congrArg f (mem_filter.mp h).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (zero p)
#print axioms fiberSum
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

