import Uniform2754ChainScalarProofRows
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
def noneMask : M := fun _ => false

theorem noCount (x : Rank8 9) (r : Run) (hr : r.valid) :
    raw4 9 (testRank 9 x noneMask) r = slots8 r * 2025 := by
  rw [raw4,jointCount _ _ _ hr]
  have ha (y : Rank8 9) : atomMass (silentSet 9 x y r) 1 noneMask = 1 := by
    simp [atomMass,cond,noneMask]
  simp only [ha,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rfl

theorem emptyBucket (x : Rank8 9) (l : List Run) (h : ∀ r ∈ l, r.valid) :
    bucket4 9 (testRank 9 x noneMask) l = (l.map (fun r => slots8 r * 2025)).sum := by
  unfold bucket4
  rw [List.map_congr_left (fun r hr => noCount x r (h r hr))]

theorem emptyBlock (x : Rank8 9) :
    block4 9 (testRank 9 x noneMask) = (30375,2025,164025,30375) := by
  rw [block4,emptyBucket _ still4 (by simp [still4,Run.valid]),
    noCount _ _ le_rfl,emptyBucket _ new4 (by simp [new4,Run.valid]),
    emptyBucket _ thru4 (by simp [thru4,Run.valid])]
  decide +kernel

theorem emptySample (x : Rank8 9) (k j : ℕ) :
    (∑ u ∈ range (k+1), ∑ v ∈ range (j+1), sample4 9 (testRank 9 x noneMask) k j u v) =
      32400^k * 194400^j := by
  have z (a b n : ℕ) : (∑ i ∈ range (n+1), selN4 a b n i) = (a+b)^n := by
    simpa [Fin.sum_univ_eq_sum_range] using (splitN4 a b n 1).symm
  simp only [sample4,emptyBlock,←mul_sum,←sum_mul,z]

theorem deltaOne (d : ℕ) : delta8 (fun _ => 1) d = if d=0 then 1 else 0 := by
  have e (i : ℕ) : delta8 (fun _ => 0) i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [delta8] using ih
  cases d <;> simp [delta8,e]

theorem censusMass (k j i : ℕ) :
    (∑ d ∈ range 5, (census k j i d:ℚ)) = (massAt k j i noneMask:ℚ) := by
  have he (m : M) : degree4 m = 0 ↔ m = noneMask := by
    simp [degree4, noneMask, funext_iff, filter_eq_empty_iff]
  have h := censusEq k j i (fun _ => 1)
  simpa [deltaOne,he] using h.symm
theorem noMass (k j : ℕ) :
    (∑ i ∈ range (k+j+1), (massAt k j i noneMask:ℚ)) =
    2025 * (32400^k * 194400^j) := by
  have e := massAtSum k j noneMask (fun _ => 1)
  simp only [mul_one,samples,Nat.cast_sum] at e
  rw [e]
  have w (u : ℕ) :
      (∑ v ∈ range (j+1), ∑ x : Rank8 9, (sample4 9 (testRank 9 x noneMask) k j u v:ℚ)) =
      ∑ x : Rank8 9, ∑ v ∈ range (j+1), (sample4 9 (testRank 9 x noneMask) k j u v:ℚ) := sum_comm
  simp_rw [w]
  rw [sum_comm]
  simp_rw [←Nat.cast_sum, emptySample]
  rw [sum_const,card_univ,show Fintype.card (Rank8 9) = 2025 by exact Fintype.card_fin _,nsmul_eq_mul]
  push_cast
  rfl

theorem fullMass (k j : ℕ) :
    (∑ i ∈ range (k+j+1), ∑ d ∈ range 5, direct k j i d) = 6^j := by
  simp_rw [direct,←sum_div,censusMass]
  rw [noMass,priceDen4,pow_add,show (194400:ℚ)=32400*6 by norm_num,mul_pow]
  field_simp

theorem directUpper : Upper (discounts direct) := by
  constructor
  · intro k j i _
    exact sum_nonneg fun d _ => mul_nonneg (directGood ..) (by positivity)
  intro k j
  rw [←fullMass k j]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro d _
  exact mul_le_of_le_one_right (directGood ..) (pow_le_one₀ (by norm_num) (by norm_num))
#print axioms directUpper
end

theorem table8_nonnegative (k h : ℕ) : 0 ≤ table8 k h := by
  rw [physicalFactor directRealizes]
  exact wordNN directGood (wordNN directGood terminalNN) 0 k h

theorem descSplit (n k h : ℕ) :
    n.descFactorial (k+h) = n.descFactorial k * (n-k).descFactorial h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [←Nat.add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,Nat.sub_sub]
    ring

def centerCensus (n k : ℕ) : Fin 3 → ℕ
  | 0 => k
  | 1 => n-k
  | _ => 0

theorem centerQuote (n k : ℕ) :
    reweight8 (centerCensus n k) table8 =
      ∑ h ∈ range (n-k+1), choose8 (1/2048) (n-k) h * table8 k h := by
  simp [reweight8, centerCensus,choose8]

theorem centerPrice (n : ℕ) :
    (∑ k ∈ range (n+1), choose8 (1/2048) n k *
      reweight8 (centerCensus n k) table8) = price physical n := by
  unfold price
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [centerQuote,mul_sum,show n+1-k=n-k+1 by omega]
  apply sum_congr rfl
  intro h _
  rw [physical,descSplit,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,choose8,choose8,pow_add,div_pow,div_pow]
  push_cast
  field_simp; simp
#print axioms centerPrice
end
end Uniform2754.ChainScalarProof
