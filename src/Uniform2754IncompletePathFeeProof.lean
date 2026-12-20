import Uniform2754IncompletePathCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
open Paths
open _root_.Uniform2754.IncompleteHistogram
open _root_.Uniform2754.IncompletePath
set_option maxHeartbeats 1500000

def fees (b : ℕ) := if b = 0 then topFees else if b = 1 then secondFees else
    if b < 8 then middleFees else lastFees

def priceAt (i : ℕ) : Qp := ((fees (i/4)).getD (i%4) 0,(Paths.radix (i/4))^2)

theorem squareShift (a i n : ℕ) : squares a (i%4) n = squares a i n := by
  have eq : _root_.Uniform2754.IncompleteHistogram.hits a (i%4) =
      _root_.Uniform2754.IncompleteHistogram.hits a i := by
    funext j x
    simp only [_root_.Uniform2754.IncompleteHistogram.hits,Nat.mod_mod]
  unfold squares
  rw [eq]

theorem countsAt (i b : ℕ) :
    2 * (fees b).getD (i%4) 0 = Paths.radix b ^ 2 + squares (Paths.lookup b) i (Paths.radix b) := by
  rw [←squareShift]
  have lt : i%4 < 4 := Nat.mod_lt _ (by decide)
  unfold fees Paths.radix Paths.lookup
  split_ifs <;> first | omega | exact topFee _ lt | exact secondFee _ lt |
    exact middleFee _ lt | exact lastFee _ lt

theorem priceExact (i : ℕ) (b : Fin 11) (hb : b.val = i/4) :
    frequencyFee i b = val (priceAt i) := by
  rw [freqCount,hb]
  unfold val priceAt
  dsimp only
  have eq := countsAt i (i/4)
  have rat : (2:ℚ) * ((fees (i/4)).getD (i%4) 0 : ℚ) =
      (Paths.radix (i/4) : ℚ)^2 + squares (Paths.lookup (i/4)) i (Paths.radix (i/4)) := by
    exact_mod_cast eq
  rw [←rat,Nat.cast_pow]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)

def feeList := (List.range 44).map priceAt

theorem feeListAt : ∀ i < 44, sendT feeList (i+1) = priceAt i := by decide +kernel

theorem sendChecksOfPrices (h : send = sendT feeList) : SendChecks := by
  intro i
  rw [h,feeListAt i.val i.isLt]
  exact ⟨pow_pos (Paths.limits _).1 _,(priceExact i.val ⟨i.val/4,by omega⟩ rfl).le⟩

#print axioms sendChecksOfPrices
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
