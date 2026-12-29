import RetainMenuLinear2752
import RetainTariffProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Reuse.Later.Walk2752.Source2752.Terminal (asleep_eq)
open RetainPacked2752 (Tables fact descend menuGroups rowNumerator pay)

theorem reorder (a on D : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ v ∈ range 16, ∑ i ∈ range (a+1), ∑ y ∈ range (D+i+1),
      ∑ j ∈ range (on+1), f v i y j) =
    ∑ j ∈ range (on+1), ∑ i ∈ range (a+1), ∑ y ∈ range (D+i+1),
      ∑ v ∈ range 16, f v i y j := by
  rw [sum_comm (s := range 16), sum_comm (s := range (on+1))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range 16), sum_comm (s := range (on+1))]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem tariff_reorder (D a on L z : ℕ) (B : Tickets) (P T : Prices) (hz : z ≤ L) :
    tariffNum D a on L 16 B P T z =
      ∑ j ∈ range (on+1), ∑ i ∈ range (a+1), ∑ y ∈ range (D+i+1), ∑ v ∈ range 16,
        descend a i * (B v i y * (P v j * 2048^j *
          sleepy (T j) (L+(a-i)+(on-j)) (z+(a-i)+(on-j)) y)) := by
  rw [tariffNum_eq _ _ _ _ _ _ _ _ _ hz]
  simp only [mul_sum]
  exact reorder a on D (fun v i y j =>
    descend a i * (B v i y * (P v j * 2048^j *
      sleepy (T j) (L+(a-i)+(on-j)) (z+(a-i)+(on-j)) y)))

private theorem pay_mul (x y : ℕ) : pay x y = x*y := by
  by_cases h : x = 0 <;> simp [pay, h]

theorem tariff_scale (q D a on L z : ℕ) (B : Tickets) (P T : Prices)
    (load : L+D+a+on = q) (hz : z ≤ L)
    (supportB : ∀ v i y, D+i < y → B v i y = 0) :
    (∑ j ∈ range (on+1), rowNumerator q a (a+on+z) D j (T j)
      (fun i y => ∑ v ∈ range 16, P v j * B v i y)) =
      fact D * 2048^(3*q) * tariffNum D a on L 16 B P T z := by
  rw [tariff_reorder _ _ _ _ _ _ _ _ hz]
  simp only [rowNumerator, add_eq, pay_mul, asleep_eq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨hn, hk, he⟩ := shift_counts q D a on L z i j load hz hi' hj'
  rw [he, hn, hk, pow_add]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (by omega : D+i+1 ≤ q+1)) ?_)
  · apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro v _
    ac_rfl
  · intro y _ hy
    have h : D+i < y := by simp only [mem_range] at hy; omega
    have zero (v : ℕ) := supportB v i y h
    simp [zero]

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
