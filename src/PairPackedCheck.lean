import PairGuardPack
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem rawCast (k : ℕ) : (raw k : ℚ) = groupedTotal (bin k) := by
  rw [←groupedSum,raw]
  simp only [Int.cast_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have e (x : Atom) : (sgn x : ℚ) = weight x := by
    unfold sgn weight sign
    split_ifs <;> norm_num
  by_cases h : k = countBoth a b <;> simp [bin,h,e]

theorem partCast (k : ℕ) (xs : List (ℕ × ℕ)) :
    (part k xs : ℚ) = column (bin k) xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold part column at *
    simp [ih,bin,mul_ite]

theorem diffCast (k : ℕ) : (diff k : ℚ) =
    groupedTotal (bin k) - column (bin k) positive + column (bin k) negative := by
  simp only [diff,Int.cast_add,Int.cast_sub,Int.cast_natCast,rawCast,partCast]

theorem groupBins (f : ℕ → ℚ) :
    (∑ k ∈ range 1021, groupedTotal (bin k) * f k) = groupedTotal f := by
  simp_rw [←groupedSum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_assoc,←mul_sum,expandBins f _ (countLe a b)]

def basis (k : ℕ) : ℚ := (radix : ℚ)^k
def Packed : Prop := groupedTotal basis = column basis positive - column basis negative

theorem packedBins (h : Packed) : Bins := by
  have hp : ∀ p ∈ positive, p.2 ≤ 1020 := by decide +kernel
  have hn : ∀ p ∈ negative, p.2 ≤ 1020 := by decide +kernel
  have eq : (∑ k ∈ range 1021, diff k * radix^k) = 0 := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_zero,diffCast,add_mul,sub_mul,
      sum_add_distrib,sum_sub_distrib]
    change (∑ k ∈ range 1021, groupedTotal (bin k) * basis k) -
      (∑ k ∈ range 1021, column (bin k) positive * basis k) +
      (∑ k ∈ range 1021, column (bin k) negative * basis k) = 0
    rw [groupBins,columnBins basis positive hp,columnBins basis negative hn]
    unfold Packed at h
    rw [h]
    ring
  intro k hk
  have z := diffCast k
  rw [uniqueDigits 1021 diff small eq k hk,Int.cast_zero] at z
  linarith only [z]

#print axioms packedBins
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
