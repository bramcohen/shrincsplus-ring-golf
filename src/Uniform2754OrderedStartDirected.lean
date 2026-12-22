import Uniform2754OrderedStartPooled
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option Elab.async false
set_option exponentiation.threshold 512

namespace Start.Pooled

/-- The prefix and suffix use inverse degree scales. The suffix includes
the common load price and the uniform cap, in millionths of G. -/
def prefixUpper (f u : ℕ) : ℚ := u / (2^160 * 64^f)
def suffixUpper (f v : ℕ) : ℚ := (v : ℚ) * 64^f / 2^100
def value (a : ℕ) : ℚ := a / 2^260

theorem priceTerm {x y : ℚ} {f u v : ℕ} (hx : x ≤ prefixUpper f u)
    (nonneg : 0 ≤ y) (hy : y ≤ suffixUpper f v) :
    x * y ≤ value (u*v) := by
  have eq : prefixUpper f u * suffixUpper f v = value (u*v) := by
    unfold prefixUpper suffixUpper value
    push_cast
    rw [show 260 = 160+100 by rfl,pow_add]
    field_simp
  rw [←eq]
  exact mul_le_mul hx hy nonneg (by unfold prefixUpper; positivity)

/-- Group by a rounded prefix significand. The removed power of two
is transferred to the suffix before summing the integer charges. -/
def invoice (B : ℕ → ℕ) := ∑ j ∈ range 4096, (j+1) * B j

variable {ι : Type} {I : Finset ι} {U V slot shift : ι → ℕ} {B : ℕ → ℕ}

structure Ledger (I : Finset ι) (U V slot shift : ι → ℕ) (B : ℕ → ℕ) : Prop where
  size : ∀ i ∈ I, slot i < 4096
  round : ∀ i ∈ I, U i ≤ (slot i + 1) * 2^(shift i)
  total : ∀ j < 4096, ∑ i ∈ I.filter (fun i => slot i = j), 2^(shift i) * V i ≤ B j

theorem Ledger.bound (h : Ledger I U V slot shift B) :
    ∑ i ∈ I, U i * V i ≤ invoice B := by
  unfold invoice
  have key : ∀ i ∈ I, slot i ∈ range 4096 := fun i hi => mem_range.mpr (h.size i hi)
  rw [←sum_fiberwise_of_maps_to key]
  refine sum_le_sum fun j hj => ?_
  refine le_trans ?_ (Nat.mul_le_mul_left (j+1) (h.total j (mem_range.mp hj)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨mem,rfl⟩ := mem_filter.mp hi
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (h.round i mem)

theorem Ledger.price (h : Ledger I U V slot shift B)
    {X Y : ι → ℚ} {f : ι → ℕ}
    (px : ∀ i ∈ I, X i ≤ prefixUpper (f i) (U i))
    (nn : ∀ i ∈ I, 0 ≤ Y i)
    (py : ∀ i ∈ I, Y i ≤ suffixUpper (f i) (V i)) :
    (∑ i ∈ I, X i * Y i) ≤ value (invoice B) := by
  refine le_trans (sum_le_sum fun i hi => priceTerm (px i hi) (nn i hi) (py i hi)) ?_
  simp only [value,←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.bound) (by positivity)

#print axioms Ledger.price
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
