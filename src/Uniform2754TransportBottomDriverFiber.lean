import Uniform2754TransportBottomDriverSwap
import Uniform2754TransportOwner
namespace Uniform2754.Menu.Transport.Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable {I C : Type} [Fintype I] [DecidableEq I] (k : I → C) (inj : Function.Injective k)
    (s : Finset (C → Answer))

def pool (I : Type) [Fintype I] [DecidableEq I] : Finset (Coins I) := univ.filter Valid
theorem good {d : Coins I} : d ∈ pool I ↔ Valid d := by
  simp only [pool,mem_filter,mem_univ,true_and]

theorem pool_pos : 0 < ((pool I).card : ℚ) := by
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  exact ⟨fun j => preimage j.2,good.mpr (fun j => label_preimage _)⟩

def Stable := ∀ T ∈ s, ∀ d : Coins I, Valid d → replace k T d ∈ s
def Kept (T : C → Answer) (d : Coins I) := ∀ i, d (i,label (T (k i))) = T (k i)
def swap (z : (C → Answer) × Coins I) := (replace k z.1 z.2,save k z.1 z.2)

include inj in
theorem average (stable : Stable k s) (f : (C → Answer) → ℚ) (fee : Coins I → ℚ)
    (upper : ∀ U ∈ s, ∀ d ∈ pool I, Kept k U d → f U ≤ fee d) :
    (∑ T ∈ s, f T) ≤ (s.card : ℚ) * ((∑ d ∈ pool I, fee d) / (pool I).card) := by
  let z := s ×ˢ pool I
  have stay (p) (h : p ∈ z) : swap k p ∈ z := by
    obtain ⟨hT,hd⟩ := mem_product.mp h
    exact mem_product.mpr ⟨stable _ hT _ (good.mp hd),good.mpr (valid k _ _ (good.mp hd))⟩
  have inv (p) (h : p ∈ z) : swap k (swap k p) = p :=
    involution k inj p.1 p.2 (good.mp (mem_product.mp h).2)
  have eq : (∑ p ∈ z, f p.1) = ∑ p ∈ z, f (swap k p).1 :=
    sum_bij' (fun p _ => swap k p) (fun p _ => swap k p) stay stay inv inv
      (fun p h => by rw [inv p h])
  have upper' : (∑ p ∈ z, f p.1) ≤ ∑ p ∈ z, fee p.2 := by
    rw [eq]
    apply sum_le_sum
    intro p hp
    exact upper _ (mem_product.mp (stay p hp)).1 _ (mem_product.mp hp).2
      (retained k inj _ _ (good.mp (mem_product.mp hp).2))
  rw [← mul_div_assoc,le_div_iff₀ pool_pos]
  simp only [z,sum_product,sum_const,nsmul_eq_mul,← mul_sum] at upper'
  rw [mul_comm]
  exact upper'

#print axioms average
end
end Uniform2754.Menu.Transport.Fiber
