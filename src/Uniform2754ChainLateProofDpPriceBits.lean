import Uniform2754ChainLateProofDpDigits
import Uniform2754LateCensusDpPrice

/-! The price routine's two date sets coincide with the physical block tests. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Finset CensusDp
noncomputable section
variable {n j t : ℕ} {b : Fin 11} {A : ℕ → Finset (Fin n)}

def failWord (t : ℕ) (last : Bool) := if last then dateMask t else 0

theorem fail_bit (d : ℕ) :
    (failWord t (decide (t=j))).testBit d = true ↔ t = j ∧ d = t%4 := by
  by_cases h : t = j
  · simp [failWord,h,dateMask,Nat.testBit_two_pow,eq_comm]
  · simp [failWord,h]

theorem fail_dates (block : t/4 = b.val) (hi : t ≤ j) (endAt : t%4 = 3 ∨ t = j) :
    unpack (failWord t (decide (t=j))) = lastDateMask j b := by
  ext d
  simp only [unpack,mem_filter,mem_univ,true_and,fail_bit,terminal_bit block hi endAt]

theorem price_dates (block : t/4 = b.val) (hi : t ≤ j) (endAt : t%4 = 3 ∨ t = j)
    (off : ∀ u > j, A u = ∅) {l : List ℕ}
    (h : l.Perm (allMasks A b.val (t+1))) :
    unpack (clearBits (coveredDates l) (failWord t (decide (t=j)))) = requiredDates A j b := by
  ext d
  rw [required_bit block hi endAt off h]
  simp only [unpack,mem_filter,mem_univ,true_and,clearBits_testBit,Bool.and_eq_true,
    coveredDates_testBit,List.any_eq_true,Bool.not_eq_true']
  rw [←Bool.not_eq_true,fail_bit]
  tauto

#print axioms price_dates
#print axioms fail_dates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
