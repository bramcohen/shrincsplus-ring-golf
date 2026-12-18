import Alias29ContactsPairLastScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 10800
variable (w : Window) (q : ℕ)

def baseEnd : ℕ := 1020*2048
def priceEnd (x : HitKey) (s : Status) : ℤ :=
  baseEnd - ((2048*s.live.toNat*x.1:ℕ):ℤ) - ((guardUnit s*x.2:ℕ):ℤ)

theorem priceEndEq (x : HitKey) (s : Status) :
    PhysicalRanks.price x s.live.toNat s.guardRate = (priceEnd x s:ℚ)/baseEnd := by
  simp only [PhysicalRanks.price,priceEnd,guardUnitEq,baseEnd,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

def columnInt (t : Column) (m : Masks.Mask) (i d : Bool) : ℤ :=
  if i then 1020 - (Masks.hitsAt realize (fun x => Masks.avoids x (realize 0 t) m)
    (pairSite 0 d false):ℤ) else 1020

def signInt (m : Masks.Mask) := ∏ i, if m i then (-1:ℤ) else 1

theorem columnIntEq (t : Column) (m : Masks.Mask) (i d : Bool) :
    (if i then fixedAvoid d false t m else 1) = (columnInt t m i d:ℚ)/1020 := by
  cases i <;> simp [columnInt,fixedAvoid] <;> ring

theorem signIntEq (m : Masks.Mask) : (signInt m:ℚ) = Masks.sign m := by
  simp [signInt,Masks.sign,Masks.pick]

def finalInt (i d : Bool) : ℤ :=
  ∑ t : Column, ∑ m : Masks.Mask, signInt m * columnInt t m i d *
    totalView w q (priceEnd (oneKey t m))

theorem terminalInt (h : validState w q) (i d : Bool) :
    terms q w i d = (finalInt w q i d:ℚ) / ((baseEnd:ℚ)^q * 1020^2) := by
  simp only [terms,finalInt,PhysicalRanks.uniform,Int.cast_sum,Int.cast_mul,
    signIntEq,totalCast,priceEndEq,columnIntEq,totalDivide w q h,sum_div,mul_sum]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro m _
  ring
#print axioms terminalInt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
