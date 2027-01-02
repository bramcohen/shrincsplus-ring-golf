import Mathlib.Algebra.Group.ForwardDiff
import Uniform2754RimArithmeticScaleSlots
import Uniform2754RimArithmeticDef
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Finset
set_option maxHeartbeats 1500000
section
/-- The entry in column m of the transform applied to the blocked-site polynomial. -/
def differenceEntry (A : ℤ) (r m : ℕ) : ℤ :=
  ∑ i ∈ range (m+1), (-1:ℤ)^(m-i) * m.choose i * (A - i)^r

theorem differenceEntry_eq (A : ℤ) (r m : ℕ) :
    differenceEntry A r m = (-1:ℤ)^r * (fwdDiff (1:ℤ))^[m] (fun y => y^r) (-A) := by
  rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  unfold differenceEntry
  apply sum_congr rfl
  intro i _
  simp only [nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_id]
  rw [show A - (i:ℤ) = -1 * (-A + i) by ring, mul_pow]
  ring

theorem differenceEntry_zero (A : ℤ) {r m : ℕ} (h : r < m) :
    differenceEntry A r m = 0 := by
  rw [differenceEntry_eq, fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply, mul_zero]

/-- One contribution of cost d has polynomial (1+z)^d. No bound on d is needed. -/
theorem costTransform (A : ℤ) (d r : ℕ) :
    (∑ m ∈ range (d+1), (d.choose m:ℤ) * differenceEntry A r m) = (A - d)^r := by
  simp_rw [differenceEntry_eq, ← mul_assoc, mul_comm _ ((-1:ℤ)^r), mul_assoc]
  rw [← mul_sum]
  have t := shift_eq_sum_fwdDiff_iter (1:ℤ) (fun y : ℤ => y^r) d (-A)
  simp only [nsmul_eq_mul,mul_one] at t
  rw [← t, ← mul_pow]
  congr 1
  ring

theorem costTransform_truncated (A : ℤ) (d r n : ℕ) (hr : r ≤ n) :
    (∑ m ∈ range (n+1), (d.choose m:ℤ) * differenceEntry A r m) = (A - d)^r := by
  rw [← costTransform A d r]
  rcases le_total n d with h|h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro m _ hmn
    rw [differenceEntry_zero A (show r < m by simp only [mem_range] at hmn; omega), mul_zero]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro m _ hmd
    rw [Nat.choose_eq_zero_of_lt (show d < m by simp only [mem_range] at hmd; omega),
      Nat.cast_zero,zero_mul]

/-- The cap n truncates the coefficients before the transform. It suffices
that the requested moment r is at most n, even when some costs exceed n. -/
theorem signedCostTransform {ι : Type*} (s : Finset ι) (w : ι → ℤ) (d : ι → ℕ)
    (A : ℤ) (r n : ℕ) (hr : r ≤ n) :
    (∑ m ∈ range (n+1), (∑ i ∈ s, w i * (d i).choose m) * differenceEntry A r m)
      = ∑ i ∈ s, w i * (A - d i)^r := by
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, costTransform_truncated _ _ _ _ hr]

theorem run_range (hs : List ℕ) (u : Cut) (n : ℕ) (g : ℕ → Pattern → Cut → ℕ → ℤ) :
    runSlots hs u (fun p v d => ∑ i ∈ range n, g i p v d) =
      ∑ i ∈ range n, runSlots hs u (g i) := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [run_add hs u (fun p v d => ∑ i ∈ range n, g i p v d) (g n), ih]

/-- Aggregation commutes with the transform, including in a single
ordered source/pattern/destination cell selected by the score g. -/
theorem slotCostTransform (hs : List ℕ) (u : Cut) (g : Pattern → Cut → ℤ)
    (A : ℤ) (r n : ℕ) (hr : r ≤ n) :
    (∑ m ∈ range (n+1), differenceEntry A r m *
      runSlots hs u (fun p v d => g p v * d.choose m)) =
      runSlots hs u (fun p v d => g p v * (A - d)^r) := by
  simp_rw [← run_mul]
  rw [← run_range hs u (n+1)
    (fun m p v d => differenceEntry A r m * (g p v * d.choose m))]
  congr 1
  funext p v d
  rw [← costTransform_truncated A d r n hr, mul_sum]
  apply sum_congr rfl
  intro m _
  ring

#print axioms signedCostTransform
#print axioms slotCostTransform
end

def incoming (T : Moments) (c h f i j : ℕ) (p : Pattern) (v : Cut) : ℤ :=
  (h.choose f : ℤ) * kernel p c f i * (h-f).choose j * T v i j

private theorem distribute {α : Type} (a : ℤ) (L : List α) (g : α → ℤ) :
    a * (L.map g).sum = (L.map (fun i => a * g i)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private theorem contract_expanded (A : ℕ) (T : Moments) (p : Pattern)
    (v : Cut) (d c h : ℕ) :
    contract A T p v d c h =
    ((List.range (h+1)).map fun f =>
      ((List.range (c+f+1)).map fun i =>
        ((List.range (h-f+1)).map fun j =>
          incoming T c h f i j p v * ((A:ℤ)-d)^(h-f-j)).sum).sum).sum := by
  simp only [contract,distribute]
  have rearrange (f i j : ℕ) :
      (h.choose f:ℤ) * ((kernel p c f i:ℤ) *
        (((h-f).choose j:ℤ) * ((A:ℤ)-d)^(h-f-j) * T v i j)) =
      incoming T c h f i j p v * ((A:ℤ)-d)^(h-f-j) := by
    unfold incoming
    ring
  simp only [rearrange]

/-- Transform of the signed blocked-site coefficients after summing the
ordered slot outcomes. The polynomial is truncated at n before evaluation. -/
def transformedBlock (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments) : Moments :=
  fun u c h =>
    ((List.range (h+1)).map fun f =>
      ((List.range (c+f+1)).map fun i =>
        ((List.range (h-f+1)).map fun j =>
          ∑ m ∈ range (n+1), differenceEntry A (h-f-j) m *
            runSlots hs u (fun p v d => incoming T c h f i j p v * d.choose m)).sum).sum).sum

theorem transformedBlock_eq (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments)
    (u : Cut) (c h : ℕ) (hh : h ≤ n) :
    transformedBlock n hs A T u c h = block hs A T u c h := by
  have tr (f i j : ℕ) := slotCostTransform hs u (incoming T c h f i j)
    A (h-f-j) n (by omega)
  simp only [transformedBlock, tr, block, contract_expanded, run_sum]

#print axioms transformedBlock_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
