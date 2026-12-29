import Uniform2752InteriorBandGross
import Uniform2752InteriorBandTransport

/-! Identify a physical coefficient with the integer row entry and
remove the out-of-range keys from the inner sum. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem cast_weight {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) (k : ℕ) :
    (if p then (2:ℚ)^k-1 else 0) = ((if q then (2:ℕ)^k-1 else 0 : ℕ) : ℚ) := by
  by_cases h : p
  · rw [if_pos h,if_pos (e.mp h),Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    norm_num
  rw [if_neg h,if_neg (mt e.mpr h),Nat.cast_zero]

theorem integer_entry (n : ℕ) (z : ℤ) (p : Key) :
    entry n z p = (Uniform2752InteriorBandTransport.entry n z p.1.val p.2.val : ℚ) := by
  simp only [entry,hit,size,Uniform2752InteriorBandTransport.entry,
    Uniform2752InteriorBandTransport.hit,decide_eq_true_eq]
  exact cast_weight Iff.rfl _

theorem integer_kind (p : Key) :
    (kind p).val = Uniform2752InteriorBandTransport.kind p.1.val p.2.val := by
  unfold kind Uniform2752InteriorBandTransport.kind
  split <;> rfl

theorem linear_sum (A : Prices) (n : ℕ) (z : ℤ) :
    linear A n z = ∑ p : Key, A ⟨2+(kind p).val,by omega⟩ * entry n z p := by
  unfold linear
  rw [← sum_fiberwise_of_maps_to (fun p _ => mem_univ (kind p))]
  exact sum_congr rfl fun i _ => by
    rw [coeff,mul_sum]
    exact sum_congr rfl fun p hp => by simp only [(mem_filter.mp hp).2]

theorem cut_keys (g : ℕ → ℕ → ℕ) (n : ℕ) (z : ℤ) (i : Fin 8) :
    (∑ x : Fin 129, g i.val x.val * Uniform2752InteriorBandTransport.entry n z i.val x.val) =
    ∑ x ∈ range (2^i.val + 1), g i.val x * Uniform2752InteriorBandTransport.entry n z i.val x := by
  have bound : 2^i.val ≤ 128 := Nat.pow_le_pow_right (by decide) (show i.val ≤ 7 by omega)
  rw [Fin.sum_univ_eq_sum_range (fun x => g i.val x * Uniform2752InteriorBandTransport.entry n z i.val x)]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro x _ hx
  have gt : ¬ x ≤ 2^i.val := by simp only [mem_range] at hx; omega
  simp [Uniform2752InteriorBandTransport.entry,gt]

#print axioms integer_entry
#print axioms cut_keys
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
