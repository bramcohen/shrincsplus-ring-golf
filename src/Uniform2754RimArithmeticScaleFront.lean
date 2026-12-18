import Uniform2754RimArithmeticScaleAffine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def frontPattern (n : ℕ) : Pattern :=
  [symCode (n/512),symCode (n/64),symCode (n/8),symCode n]

def massPatterns : Hist Pattern := [
  (frontPattern 1755,16),
  (frontPattern 1759,-16),
  (frontPattern 1787,-16),
  (frontPattern 1791,16),
  (frontPattern 2011,-16),
  (frontPattern 2015,16),
  (frontPattern 2043,16),
  (frontPattern 2047,-16),
  (frontPattern 3803,-16),
  (frontPattern 3807,16),
  (frontPattern 3835,16),
  (frontPattern 3839,-16),
  (frontPattern 4059,16),
  (frontPattern 4063,-16),
  (frontPattern 4091,-16),
  (frontPattern 4095,16)]

def costPatterns : Hist Pattern := [
  (frontPattern 1785,8),
  (frontPattern 1786,8),
  (frontPattern 1787,-16),
  (frontPattern 1789,-8),
  (frontPattern 1790,-8),
  (frontPattern 1791,16),
  (frontPattern 1995,8),
  (frontPattern 1999,-8),
  (frontPattern 2003,8),
  (frontPattern 2007,-8),
  (frontPattern 2011,-16),
  (frontPattern 2015,16),
  (frontPattern 2027,-8),
  (frontPattern 2031,8),
  (frontPattern 2035,-8),
  (frontPattern 2039,8),
  (frontPattern 2041,-8),
  (frontPattern 2042,-8),
  (frontPattern 2043,32),
  (frontPattern 2045,8),
  (frontPattern 2046,8),
  (frontPattern 2047,-32),
  (frontPattern 3675,8),
  (frontPattern 3679,-8),
  (frontPattern 3707,-8),
  (frontPattern 3711,8),
  (frontPattern 3739,8),
  (frontPattern 3743,-8),
  (frontPattern 3771,-8),
  (frontPattern 3775,8),
  (frontPattern 3803,-16),
  (frontPattern 3807,16),
  (frontPattern 3833,-8),
  (frontPattern 3834,-8),
  (frontPattern 3835,32),
  (frontPattern 3837,8),
  (frontPattern 3838,8),
  (frontPattern 3839,-32),
  (frontPattern 3931,-8),
  (frontPattern 3935,8),
  (frontPattern 3963,8),
  (frontPattern 3967,-8),
  (frontPattern 3995,-8),
  (frontPattern 3999,8),
  (frontPattern 4027,8),
  (frontPattern 4031,-8),
  (frontPattern 4043,-8),
  (frontPattern 4047,8),
  (frontPattern 4051,-8),
  (frontPattern 4055,8),
  (frontPattern 4059,32),
  (frontPattern 4063,-32),
  (frontPattern 4075,8),
  (frontPattern 4079,-8),
  (frontPattern 4083,8),
  (frontPattern 4087,-8),
  (frontPattern 4089,8),
  (frontPattern 4090,8),
  (frontPattern 4091,-48),
  (frontPattern 4093,-8),
  (frontPattern 4094,-8),
  (frontPattern 4095,48)]

def front (g0 g1 : Pattern → ℤ) : ℤ :=
  eval massPatterns g0 + eval costPatterns g1

def returned : Hist Route := massPatterns.map fun z => ((z.1,(0,0)),z.2)

private theorem front_eq {H : ℕ} (B : Bank H) (K : Bank (H-2))
    (hm : massRows (B.val (0,0)) K.val = returned)
    (hc : firstRows (B.val (0,0)) K.val = costPatterns)
    (g0 : Pattern → Cut → ℤ) (g1 : Pattern → ℤ) :
    front (fun p => g0 p (0,0)) g1 =
    runSlots [H,H-1,H-2,H-2-1] (0,0) (fun p v d => g0 p v + (d:ℤ)*g1 p) := by
  rw [← affine_eq B K,affine,hm,hc]
  simp only [front,returned,eval,List.map_map,Function.comp_def]

theorem early_mass : massRows (bank9.val (0,0)) bank7.val = returned := by decide +kernel
theorem early_cost : firstRows (bank9.val (0,0)) bank7.val = costPatterns := by decide +kernel

theorem front_early (g0 : Pattern → Cut → ℤ) (g1 : Pattern → ℤ) :
    front (fun p => g0 p (0,0)) g1 =
    runSlots [9,8,7,6] (0,0) (fun p v d => g0 p v + (d:ℤ)*g1 p) :=
  front_eq bank9 bank7 early_mass early_cost g0 g1

#print axioms front_early

theorem late_mass : massRows (bank5.val (0,0)) bank3.val = returned := by decide +kernel
theorem late_cost : firstRows (bank5.val (0,0)) bank3.val = costPatterns := by decide +kernel

theorem front_late (g0 : Pattern → Cut → ℤ) (g1 : Pattern → ℤ) :
    front (fun p => g0 p (0,0)) g1 =
    runSlots [5,4,3,2] (0,0) (fun p v d => g0 p v + (d:ℤ)*g1 p) :=
  front_eq bank5 bank3 late_mass late_cost g0 g1

#print axioms front_late

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
