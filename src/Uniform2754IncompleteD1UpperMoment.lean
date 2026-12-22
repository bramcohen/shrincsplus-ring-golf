import Uniform2754IncompleteD1ClassFold

namespace Uniform2754.D1.Fresh
open Finset
set_option Elab.async false
set_option exponentiation.threshold 4096

def upperTable (u q : ℕ) (cap : ℕ × ℕ → ℕ) (z : ℕ × ℕ) :=
  upperCost u q z.1 (cap z)

theorem shortPlan : ∀ k : Fin 3, plan 1 k = [] := by decide +kernel

/-- The two price obligations of MomentFields, independent of the route model. -/
structure UpperPrices (u q : ℕ) (anchors : List ℕ) (charge : ℕ → ℕ × ℕ → ℚ)
    (cap : ℕ × ℕ → ℕ) : Prop where
  pos : 0 < (upperScale u q : ℚ)
  checked : ∀ z ∈ classPairs q, ∀ b ∈ 28::anchors, z.1 ≤ b →
    charge b z ≤ (cap z : ℚ) / 2^256
  round : ∀ z ∈ classPairs q,
    selectedPrice u z.1 q anchors (fun _ => (cap z : ℚ) / 2^256) * upperScale u q ≤
      (upperTable u q cap z : ℚ)

theorem upperPrices {u q : ℕ} (hu : 1 < u) (hq : q ≤ 28)
    {anchors : List ℕ} (empty : anchors = []) {charge : ℕ → ℕ × ℕ → ℚ}
    {cap : ℕ × ℕ → ℕ}
    (checked : ∀ z ∈ classPairs q, charge 28 z ≤ (cap z : ℚ) / 2^256) :
    UpperPrices u q anchors charge cap where
  pos := Nat.cast_pos.mpr (upperScalePos hu _)
  checked := by
    intro z hz b hb _
    rw [empty,List.mem_singleton] at hb
    subst b
    exact checked _ hz
  round := by
    intro z hz
    rw [empty]
    have hc := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
    exact (upperExact hu hq (Nat.le_of_lt_succ hc) (cap z)).le

#print axioms upperPrices
#print axioms shortPlan
end Uniform2754.D1.Fresh
