import Alias29ContactsPairVacant
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10800

variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (R d : ℕ)
def openCommon :=
  openBooth u b (fun _ => false) .centered none v R none ^ k *
    ∏ i, ∑ x, openSeat u b v R m i x
def openBand (s : Bool) :=
  openBooth u b (fun _ => false) .pending (some s) v R none
def openLocal :=
  fees n m * (∏ a, openBand u b v R a ^ room (hue (m:=m)) n a) *
    openCommon u b k m v R
def openMix :=
  d.descFactorial (2*m.card) * (openBand u b v R false+openBand u b v R true)^(d-2*m.card) *
    openCommon u b k m v R

theorem vacantLocal :
    freeCode u b k n m v R = (radix b)^(populationSize k n+1) * openLocal u b k n m v R := by
  by_cases y : fees n m = 0
  · simp only [freeCode,codeTerm,openLocal,y,mul_zero,zero_mul]
  rw [freeCode,codeTerm,vacantPair,←slots k n m y]
  simp only [vacantBooth,openLocal,openBand,openCommon,mul_pow,prod_mul_distrib,
    prod_pow_eq_pow_sum,pow_add,pow_one]
  ring

theorem vacantMixed :
    mixedFree u b k d m v R = (radix b)^(k+d+1) * openMix u b k m v R d := by
  by_cases y : d<2*m.card
  · simp only [mixedFree,openMix,Nat.descFactorial_of_lt y,zero_mul,mul_zero]
  have f : (radix b)^(k+d+1) =
      (radix b)^k * (radix b)^(d-2*m.card) * (radix b)^(2*m.card)*radix b := by
    rw [←pow_add,←pow_add,←pow_succ,show k+(d-2*m.card)+2*m.card+1=k+d+1 by omega]
  simp only [mixedFree,openMix,openBand,openCommon,vacantPair,vacantBooth,←mul_add,mul_pow,f]
  ring
#print axioms vacantLocal
#print axioms vacantMixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
