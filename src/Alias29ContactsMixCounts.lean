import Alias29ContactsSigned
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks FastPairs
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

theorem numSite (i : Column) (m : Mask) :
    price (oneKey i m) (1/7) (1/7) = (↑(centerAt i m 0) + ↑(offAt i m)) / 7140 ∧
    price (oneKey i m) 1 0 = ↑(centerAt i m 0)/1020 ∧
    price (oneKey i m) 0 (1/6) = ↑(offAt i m)/6120 := by
  have a := congrArg (fun n : ℕ => (n : ℚ)) (centerTotal i m)
  have b := congrArg (fun n : ℕ => (n : ℚ)) (offTotal i m)
  push_cast at a b
  unfold price
  constructor
  · linarith
  constructor <;> linarith

theorem mixFormula (n : ℕ) : mixPrice n =
    (evaluate (totalPower n) 165 : ℚ) / (1020 * 7140^n) := by
  rewrite [mixPrice,iid,signedCount,sum_div]
  apply sum_congr rfl
  intro i _
  rewrite [mul_sum,sum_div]
  apply sum_congr rfl
  intro m _
  rewrite [(numSite i m).1,div_pow]
  unfold uniform totalPower
  push_cast
  ring

theorem mixZero : mixPrice 0 = 0 := by rw [mixFormula,mix0];norm_num
theorem mixOne : mixPrice 1 = 2320/7282800 := by rw [mixFormula,mix1];norm_num
theorem mixTwo : mixPrice 2 = 398525632/51999192000 := by rw [mixFormula,mix2];norm_num
theorem mixThree : mixPrice 3 = 13860051953680/371274230880000 := by rw [mixFormula,mix3];norm_num

def firstCond (k r : ℕ) :=
  ∑ i : Column, uniform i * ∑ m : Mask, Masks.sign m *
    (price (oneKey i m) 1 0 ^ k * price (oneKey i m) 0 (1/6) ^ r)

theorem firstFormula (k r : ℕ) : firstCond k r =
    (evaluate (FastPairs.mono k r) 165 : ℚ) / (1020 * 1020^k * 6120^r) := by
  rewrite [firstCond,signedCount,sum_div]
  apply sum_congr rfl
  intro i _
  rewrite [mul_sum,sum_div]
  apply sum_congr rfl
  intro m _
  rewrite [(numSite i m).2.1,(numSite i m).2.2,div_pow,div_pow]
  unfold uniform FastPairs.mono
  push_cast
  ring
theorem firstCond00 : firstCond 0 0 = 0/1020 := by rw [firstFormula,FastPairs.first00];norm_num
theorem firstCond01 : firstCond 0 1 = 0/6242400 := by rw [firstFormula,FastPairs.first01];norm_num
theorem firstCond02 : firstCond 0 2 = 37114784/38203488000 := by rw [firstFormula,FastPairs.first02];norm_num
theorem firstCond03 : firstCond 0 3 = 4209666811824/233805346560000 := by rw [firstFormula,FastPairs.first03];norm_num
theorem firstCond10 : firstCond 1 0 = 2320/1040400 := by rw [firstFormula,FastPairs.first10];norm_num
theorem firstCond11 : firstCond 1 1 = 141335108/6367248000 := by rw [firstFormula,FastPairs.first11];norm_num
theorem firstCond12 : firstCond 1 2 = 2333184107268/38967557760000 := by rw [firstFormula,FastPairs.first12];norm_num
theorem firstCond13 : firstCond 1 3 = 25941706890394892/238481453491200000 := by rw [firstFormula,FastPairs.first13];norm_num
theorem firstCond20 : firstCond 2 0 = 78740632/1061208000 := by rw [firstFormula,FastPairs.first20];norm_num
theorem firstCond21 : firstCond 2 1 = 811814456340/6494592960000 := by rw [firstFormula,FastPairs.first21];norm_num
theorem firstCond22 : firstCond 2 2 = 7106407847173684/39746908915200000 := by rw [firstFormula,FastPairs.first22];norm_num
theorem firstCond23 : firstCond 2 3 = 56495466057472337532/243251082561024000000 := by rw [firstFormula,FastPairs.first23];norm_num
theorem firstCond30 : firstCond 3 0 = 215389451032/1082432160000 := by rw [firstFormula,FastPairs.first30];norm_num
theorem firstCond31 : firstCond 3 1 = 1646009310146444/6624484819200000 := by rw [firstFormula,FastPairs.first31];norm_num
theorem firstCond32 : firstCond 3 2 = 12022966364305697052/40541847093504000000 := by rw [firstFormula,FastPairs.first32];norm_num
theorem firstCond33 : firstCond 3 3 = 84847606515483360614420/248116104212244480000000 := by rw [firstFormula,FastPairs.first33];norm_num

#print axioms firstCond33
#print axioms mixThree
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
