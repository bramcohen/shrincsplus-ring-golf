import Uniform2754TransportJoint
import Uniform2754TransportOwner
namespace Uniform2754.Menu.Transport.Fiber
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option exponentiation.threshold 550

abbrev Coins (I : Type) := I × Label → Answer
def Valid {I : Type} (draw : Coins I) := ∀ j, label (draw j) = j.2

variable {I C : Type} (k : I → C) (inj : Function.Injective k)
    (T : C → Answer) (d : Coins I)

/-- Exchange one conditional draw for each distinct selected cell. The
draw table has an independent slot for every possible reduced value. -/
def replace : C → Answer :=
  Function.extend k (fun i => d (i,label (T (k i)))) T

def save : Coins I := fun j =>
  if j.2 = label (T (k j.1)) then T (k j.1) else d j

include inj in
theorem on_key (i : I) : replace k T d (k i) = d (i,label (T (k i))) :=
  inj.extend_apply _ _ i

theorem off_key {c : C} (h : ¬∃ i, k i = c) : replace k T d c = T c := by
  simp [replace,Function.extend,h]

theorem valid (good : Valid d) : Valid (save k T d) := by
  intro j
  rw [save]
  split
  · exact (by assumption : j.2 = label (T (k j.1))).symm
  exact good _

include inj
theorem reduced (good : Valid d) (c : C) : label (replace k T d c) = label (T c) := by
  by_cases h : ∃ i, k i = c
  · obtain ⟨i,rfl⟩ := h
    rw [on_key k inj]
    exact good _
  rw [off_key k T d h]

theorem retained (good : Valid d) (i : I) :
    d (i,label (replace k T d (k i))) = replace k T d (k i) := by
  rw [reduced k inj T d good,on_key k inj]

theorem involution (good : Valid d) :
    (replace k (replace k T d) (save k T d),save k (replace k T d) (save k T d)) = (T,d) := by
  apply Prod.ext
  · funext c
    by_cases h : ∃ i, k i = c
    · obtain ⟨i,rfl⟩ := h
      change replace k (replace k T d) (save k T d) (k i) = T (k i)
      rw [on_key k inj,reduced k inj T d good,save]
      simp
    · exact (off_key k _ _ h).trans (off_key k _ _ h)
  · funext j
    change save k (replace k T d) (save k T d) j = d j
    rw [save,reduced k inj T d good]
    split
    · rename_i e
      rw [on_key k inj T d,← e]
    · rename_i e
      rw [save,if_neg e]
end
noncomputable section
open Finset
open scoped Classical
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
end
end Uniform2754.Menu.Transport.Fiber
