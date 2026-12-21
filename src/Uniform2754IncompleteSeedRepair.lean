import Uniform2754IncompleteWaveSeed
import Alias29PinAllWays
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem slot_eq (i h : ℕ) (hi : h ≤ 28) :
    spot repairPrice flat 28 i h 0 = (_root_.Alias29.FastEnd.layouts h : ℚ≥0) := by
  have eq : ∀ j < 29, (if 1 ≤ j then (_root_.Uniform2754.IncompleteSeedForm.rho j).toNat else 0)
      = _root_.Alias29.FastEnd.layouts j := by decide +kernel
  rw [←eq h (by omega)]
  simp [spot,lin,repairPrice,flat,hi]

def slots (b : ℕ) (L : List ℕ) := L.foldr
  (fun j acc => pmul (spot repairPrice flat 28 (b+j+1)) acc) pone

theorem slots_eq (b : ℕ) (L : List ℕ) (n h : ℕ) (hn : n ≤ 28) (hi : h ≤ n) :
    slots b L h 0 = (((shapePoly n)^L.length).coeff h : ℚ≥0) := by
  induction L generalizing h with
  | nil => simp [slots,pone,Polynomial.coeff_one]
  | cons a L ih =>
    change pmul (spot repairPrice flat 28 (b+a+1)) (slots b L) h 0 = _
    rw [List.length_cons,pow_succ',Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum]
    simp only [pmul,zero_add,range_one,sum_singleton,Nat.sub_zero]
    apply sum_congr rfl
    intro j hj
    have hlt := mem_range.mp hj
    rw [slot_eq _ j (by omega),ih (h-j) (by omega),shapeCoeff8 n j (by omega),Nat.cast_mul]

theorem repair_eq (b m h : ℕ) (hi : h ≤ 28) :
    repair repairPrice flat 28 b m h 0 = (ways (failedSlots m).length h : ℚ≥0) := by
  rw [waysEq8 28 _ _ hi]
  exact slots_eq b (failedSlots m) 28 h le_rfl hi

#print axioms repair_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
