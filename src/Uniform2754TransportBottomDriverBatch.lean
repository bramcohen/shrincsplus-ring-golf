import Uniform2754TransportBottomDriverProbe
namespace Uniform2754.Menu.Transport.Probe
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option exponentiation.threshold 550

variable {D : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)
    (small : ∀ i, (E i).card ≤ 24)

/-- Each step can depend on prior disclosures. A second probe can price an
output comparison, or an independently averaged output can use the offset. -/
def tally (qs : List (Query D)) (offset : ℚ) (x : D → Label) :=
  (qs.map (fun q => debit q x)).sum + offset

include small in
theorem batch (qs : List (Query D)) (offset : ℚ) (blind : ∀ q ∈ qs, Blind E q) :
    (∑ x ∈ box E, weight E x * tally qs offset x) ≤ qs.length * ceiling + offset := by
  induction qs with
  | nil =>
    simp only [tally,List.map_nil,List.sum_nil,zero_add,List.length_nil,Nat.cast_zero,zero_mul]
    rw [← sum_mul,total E small,one_mul]
  | cons q qs ih =>
    have add (x : D → Label) :
        tally (q::qs) offset x = debit q x + tally qs offset x := by
      simp only [tally,List.map_cons,List.sum_cons,add_assoc]
    simp only [add,mul_add,sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    rw [add_comm _ ceiling,add_assoc]
    exact add_le_add (average E small q (blind q (by simp)))
      (ih (fun t ht => blind t (by simp [ht])))

theorem input (n : ℕ) : n * ceiling ≤ (n : ℚ) * f :=
  mul_le_mul_of_nonneg_left exact_limits.2.2.1 (Nat.cast_nonneg n)

theorem fresh (n : ℕ) : n * ceiling + n * m ≤ (n : ℚ) * c := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left exact_limits.2.2.2.1 (Nat.cast_nonneg n)

theorem double (n : ℕ) : ((2*n : ℕ) : ℚ) * ceiling ≤ (n : ℚ) * c := by
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2 : ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_left exact_limits.2.2.2.2 (Nat.cast_nonneg n)

#print axioms batch
end
end Uniform2754.Menu.Transport.Probe
