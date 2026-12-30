import SourceSliceDirect2752

/-! SourceLoadProjection2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

open RetainBatch2752 (adaptive adaptive_eq)

def projection (q S : ℕ) := q.descFactorial S * (28-S).factorial

private theorem cut_fall (q S f : ℕ) :
    q.descFactorial (S+f) = q.descFactorial S * (q-S).descFactorial f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ (q-S) f, Nat.sub_sub]
    ac_rfl

theorem projection_choose (q S f : ℕ) (hf : f ≤ 28-S) :
    projection q (S+f) * (28-S).choose f = projection q S * (q-S).choose f := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos f)
  unfold projection
  rw [cut_fall, ← Nat.sub_sub 28 S f, Nat.descFactorial_eq_factorial_mul_choose (q-S) f]
  calc
    _ = q.descFactorial S * ((q-S).choose f * f.factorial) *
        ((28-S).choose f * f.factorial * (28-S-f).factorial) := by ac_rfl
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hf]; ac_rfl

theorem projection_free {q : ℕ} (hq : q ≤ 28) (S r d a : ℕ) (F G : ℕ → ℕ)
    (h : ∀ f ≤ 28-S, F f = projection q (S+f) * a * G f) :
    freeNat (28-S) 28 r d F =
      projection q S * (d^(28-q) * a) * freeNat (q-S) q r d G := by
  have extn : freeNat (q-S) q r d G =
      ∑ f ∈ range (28-S+1), (q-S).choose f * r^f * d^(q-f) * G f := by
    unfold freeNat
    apply sum_subset (range_mono (by omega))
    intro f _ hf
    rw [mem_range] at hf
    rw [Nat.choose_eq_zero_of_lt (by omega : q-S < f)]
    simp
  rw [extn, Finset.mul_sum]
  unfold freeNat
  refine sum_congr rfl ?_
  intro f hf
  rw [mem_range] at hf
  have le : f ≤ 28-S := by omega
  rw [h f le]
  calc
    _ = projection q (S+f) * (28-S).choose f * (r^f * d^(28-f) * a * G f) := by ac_rfl
    _ = _ := by
      rw [projection_choose q S f le]
      by_cases ok : f ≤ q-S
      · rw [show 28-f = (28-q)+(q-f) by omega, pow_add]
        ac_rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega : q-S < f)]
        simp

theorem projection_dual (n p a : ℕ) (F G : ℕ → ℕ → ℕ)
    (h : ∀ t ≤ p, ∀ e ≤ n-p, F (t+e) t = a * G (t+e) t) :
    dualNat n p F = a * dualNat n p G := by
  unfold dualNat scanNat
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro t ht
  rw [mem_range] at ht
  simp only [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro e he
  rw [mem_range] at he
  rw [h t (by omega) e (by omega)]
  ac_rfl

#print axioms projection
#print axioms cut_fall
#print axioms projection_choose
#print axioms projection_free
#print axioms projection_dual
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
