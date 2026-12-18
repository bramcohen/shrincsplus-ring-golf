import Uniform2754HighSourceAggregate
import Uniform2754HighSourceFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def tagFee (t r : ℕ) (d : ℤ) :=
  if d.natAbs≥2 then min (baseFee t r * priorFee d) (outerFee t r)
  else baseFee t r * priorFee d

theorem tagFees {t r j h : ℕ} {d : ℤ} (lo : -4≤d) (hi : d≤4)
    (pos : 1≤r) (time : r≤t)
    (suffix : h<2^(t-r)) (last : 0<t-r → 0<h) (m : release (t-r) j h d) :
    let raw := 2^(11-(t-r+j))
    raw ≤ tagFee t r d ∨ (r=t ∧ d=1 ∧ j=9 ∧ raw=4 ∧ baseFee t r=2) := by
  obtain ⟨u,e,f⟩ := ageFees lo hi pos time suffix last m
  refine u.imp_left fun v => ?_
  rw [tagFee]
  split
  · apply le_min v
    by_cases l : d.natAbs>2
    · exact e l
    refine (f (by omega)).trans ?_
    unfold aliasFee outerFee
    dsimp
    split_ifs <;> omega
  exact v

variable {n : ℕ}
def tagRate (i : ℕ) (U C : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) : ℚ :=
  if a∈C then 2 else if a∈U then 1 else tagFee (i+1) (r a) (d a)

theorem tagLe (i : ℕ) (U C : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) :
    tagRate i U C r d a ≤ baseRate i U C r d a := by
  unfold tagRate baseRate tagFee
  split_ifs <;> simp

theorem tagPos (i : ℕ) (U C : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) :
    1 ≤ tagRate i U C r d a := by
  unfold tagRate tagFee outerFee baseFee priorFee
  dsimp
  split_ifs <;> norm_num
theorem priceTags (i : ℕ) (R U C : Finset (Fin n)) (d₁ : Disjoint U R)
    (d₂ : Disjoint C (R ∪ U)) (r : Fin n → ℕ) (d : Fin n → ℤ) (g : ℚ) (one : 1≤g) :
    (((∏ a ∈ R, tagFee (i+1) (r a) (d a) : ℕ) : ℚ) / 2048^R.card) *
        (g/2048)^U.card * (2/2048)^C.card ≤
    ∏ a ∈ R ∪ U ∪ C, tagRate i U C r d a * (g/2048) := by
  rw [prod_union d₂.symm,prod_union d₁.symm]
  have pos : 0≤g := by linarith
  have ub (a : Fin n) (ha : a∈U) : tagRate i U C r d a=1 := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_right R ha)
    simp [tagRate,e,ha]
  have rb (a : Fin n) (ha : a∈R) : tagRate i U C r d a =
      ((tagFee (i+1) (r a) (d a):ℕ):ℚ) := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_left U ha)
    simp [tagRate,e,Finset.disjoint_right.mp d₁ ha]
  have cb (a : Fin n) (ha : a∈C) : tagRate i U C r d a=2 := by simp [tagRate,ha]
  simp only [prod_mul_distrib,prod_const,prod_congr rfl rb,prod_congr rfl ub,
    prod_congr rfl cb,one_pow,one_mul,Nat.cast_prod]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul _ le_rfl (by positivity) (by positivity)
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)) (by positivity)
  · rw [←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
#print axioms priceTags
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
