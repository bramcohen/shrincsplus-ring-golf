import Uniform2754IncompleteSeedScale
import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)


def WordLaw (t : Fin 11) := ∀ (v : Masks.Mask) (k n : ℕ) (F : ℕ → ℚ),
    (∑ i ∈ range (n+k+1), scaled v k n i * F i) =
    ∑ u ∈ range (k+1), ∑ z ∈ range (n+1), moment8 k n u z t v * F (u+z)

def stepBill (v : Masks.Mask) (F : ℕ → ℕ → ℚ) (k h : ℕ) :=
  ∑ n ∈ range (h+1), (h.choose n : ℚ) * ∑ i ∈ range (n+k+1), scaled v k n i * F i (h-n)

theorem bill_eq (k h : ℕ) (cap : k+h ≤ 28) :
    (h.factorial : ℚ) * (unpaidWords flat k h : ℚ) =
      ∑ v : Masks.Mask × Masks.Mask,
        stepBill v.1 (stepBill v.2 (terminalPrice8 (degree4 v.1 + degree4 v.2))) k h := by
  rw [groupWords k h cap]
  simp only [stepBill,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact pair_scale k h n i a b (Nat.le_of_lt_succ (mem_range.mp hn))
    (Nat.le_of_lt_succ (mem_range.mp ha))

theorem back_bill (law : WordLaw 10) (d k h : ℕ) (v : Masks.Mask) :
    stepBill v (terminalPrice8 d) k h = back8 d k h v := by
  unfold stepBill back8
  apply sum_congr rfl
  intro n _
  rw [law v k n (fun i => terminalPrice8 d i (h-n))]
  simp only [mul_sum,mul_assoc]

theorem words_table (first : WordLaw 9) (second : WordLaw 10)
    (k h : ℕ) (cap : k+h ≤ 28) :
    (h.factorial : ℚ) * (unpaidWords flat k h : ℚ) = table8 k h := by
  rw [bill_eq k h cap,Fintype.sum_prod_type,table8]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [stepBill,mix8]
  apply sum_congr rfl
  intro n _
  simp only [back_bill second]
  rw [first v k n (fun i => back8 (degree4 v + degree4 w) i (h-n) w)]
  simp only [mul_sum,mul_assoc]

#print axioms words_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
