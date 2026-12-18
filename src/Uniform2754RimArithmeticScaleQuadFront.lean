import Uniform2754RimArithmeticScaleQuad
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
def sidePatterns : Hist Pattern := [
  (frontPattern 731,8),
  (frontPattern 735,-8),
  (frontPattern 763,-8),
  (frontPattern 767,8),
  (frontPattern 987,-8),
  (frontPattern 991,8),
  (frontPattern 1019,8),
  (frontPattern 1023,-8),
  (frontPattern 1243,8),
  (frontPattern 1247,-8),
  (frontPattern 1275,-8),
  (frontPattern 1279,8),
  (frontPattern 1499,-8),
  (frontPattern 1503,8),
  (frontPattern 1531,8),
  (frontPattern 1535,-8),
  (frontPattern 2779,-8),
  (frontPattern 2783,8),
  (frontPattern 2811,8),
  (frontPattern 2815,-8),
  (frontPattern 3035,8),
  (frontPattern 3039,-8),
  (frontPattern 3067,-8),
  (frontPattern 3071,8),
  (frontPattern 3291,-8),
  (frontPattern 3295,8),
  (frontPattern 3323,8),
  (frontPattern 3327,-8),
  (frontPattern 3547,8),
  (frontPattern 3551,-8),
  (frontPattern 3579,-8),
  (frontPattern 3583,8)]

def firstByCut : Hist Route := [
  ((frontPattern 1759,(0, 0)),-16),
  ((frontPattern 1759,(0, 1)),8),
  ((frontPattern 1759,(1, 0)),8),
  ((frontPattern 1785,(0, 0)),8),
  ((frontPattern 1786,(0, 0)),8),
  ((frontPattern 1787,(0, 0)),-16),
  ((frontPattern 1789,(0, 0)),-8),
  ((frontPattern 1790,(0, 0)),-8),
  ((frontPattern 1791,(0, 0)),32),
  ((frontPattern 1791,(0, 1)),-8),
  ((frontPattern 1791,(1, 0)),-8),
  ((frontPattern 1995,(0, 0)),8),
  ((frontPattern 1999,(0, 0)),-8),
  ((frontPattern 2003,(0, 0)),8),
  ((frontPattern 2007,(0, 0)),-8),
  ((frontPattern 2011,(0, 0)),-16),
  ((frontPattern 2015,(0, 0)),32),
  ((frontPattern 2015,(0, 1)),-8),
  ((frontPattern 2015,(1, 0)),-8),
  ((frontPattern 2027,(0, 0)),-8),
  ((frontPattern 2031,(0, 0)),8),
  ((frontPattern 2035,(0, 0)),-8),
  ((frontPattern 2039,(0, 0)),8),
  ((frontPattern 2041,(0, 0)),-8),
  ((frontPattern 2042,(0, 0)),-8),
  ((frontPattern 2043,(0, 0)),32),
  ((frontPattern 2045,(0, 0)),8),
  ((frontPattern 2046,(0, 0)),8),
  ((frontPattern 2047,(0, 0)),-48),
  ((frontPattern 2047,(0, 1)),8),
  ((frontPattern 2047,(1, 0)),8),
  ((frontPattern 3675,(0, 0)),8),
  ((frontPattern 3679,(0, 0)),-8),
  ((frontPattern 3707,(0, 0)),-8),
  ((frontPattern 3711,(0, 0)),8),
  ((frontPattern 3739,(0, 0)),8),
  ((frontPattern 3743,(0, 0)),-8),
  ((frontPattern 3771,(0, 0)),-8),
  ((frontPattern 3775,(0, 0)),8),
  ((frontPattern 3803,(0, 0)),-16),
  ((frontPattern 3807,(0, 0)),32),
  ((frontPattern 3807,(0, 1)),-8),
  ((frontPattern 3807,(1, 0)),-8),
  ((frontPattern 3833,(0, 0)),-8),
  ((frontPattern 3834,(0, 0)),-8),
  ((frontPattern 3835,(0, 0)),32),
  ((frontPattern 3837,(0, 0)),8),
  ((frontPattern 3838,(0, 0)),8),
  ((frontPattern 3839,(0, 0)),-48),
  ((frontPattern 3839,(0, 1)),8),
  ((frontPattern 3839,(1, 0)),8),
  ((frontPattern 3931,(0, 0)),-8),
  ((frontPattern 3935,(0, 0)),8),
  ((frontPattern 3963,(0, 0)),8),
  ((frontPattern 3967,(0, 0)),-8),
  ((frontPattern 3995,(0, 0)),-8),
  ((frontPattern 3999,(0, 0)),8),
  ((frontPattern 4027,(0, 0)),8),
  ((frontPattern 4031,(0, 0)),-8),
  ((frontPattern 4043,(0, 0)),-8),
  ((frontPattern 4047,(0, 0)),8),
  ((frontPattern 4051,(0, 0)),-8),
  ((frontPattern 4055,(0, 0)),8),
  ((frontPattern 4059,(0, 0)),32),
  ((frontPattern 4063,(0, 0)),-48),
  ((frontPattern 4063,(0, 1)),8),
  ((frontPattern 4063,(1, 0)),8),
  ((frontPattern 4075,(0, 0)),8),
  ((frontPattern 4079,(0, 0)),-8),
  ((frontPattern 4083,(0, 0)),8),
  ((frontPattern 4087,(0, 0)),-8),
  ((frontPattern 4089,(0, 0)),8),
  ((frontPattern 4090,(0, 0)),8),
  ((frontPattern 4091,(0, 0)),-48),
  ((frontPattern 4093,(0, 0)),-8),
  ((frontPattern 4094,(0, 0)),-8),
  ((frontPattern 4095,(0, 0)),64),
  ((frontPattern 4095,(0, 1)),-8),
  ((frontPattern 4095,(1, 0)),-8)]

def sideFront (g0 : Pattern → ℤ) := eval sidePatterns g0

def quadFront (g0 : Pattern → ℤ) (g1 : Pattern → Cut → ℤ) :=
  eval massPatterns g0 + eval firstByCut (fun z => g1 z.1 z.2)

def sideReturned : Hist Route := sidePatterns.map fun z => ((z.1,(0,0)),z.2)

theorem early_cut : cutCosts (bank9.val (0,0)) bank7.val = firstByCut := by decide +kernel
theorem early_square : squareMasks (bank9.val (0,0)) bank7.val = [] := by decide +kernel

theorem quadFront_early (g0 g1 : Pattern → Cut → ℤ) (g2 : List Bool → ℤ) :
    quadFront (fun p => g0 p (0,0)) g1 =
    runSlots [9,8,7,6] (0,0)
      (fun p v d => g0 p v + (d:ℤ)*g1 p v + (d:ℤ)^2*g2 (bits p)) := by
  rw [quad_reduce bank9 bank7,early_mass,early_cut,early_square,eval_nil,add_zero]
  simp only [quadFront,returned,eval,List.map_map,Function.comp_def]

#print axioms quadFront_early

theorem late_cut : cutCosts (bank5.val (0,0)) bank3.val = firstByCut := by decide +kernel
theorem late_square : squareMasks (bank5.val (0,0)) bank3.val = [] := by decide +kernel

theorem quadFront_late (g0 g1 : Pattern → Cut → ℤ) (g2 : List Bool → ℤ) :
    quadFront (fun p => g0 p (0,0)) g1 =
    runSlots [5,4,3,2] (0,0)
      (fun p v d => g0 p v + (d:ℤ)*g1 p v + (d:ℤ)^2*g2 (bits p)) := by
  rw [quad_reduce bank5 bank3,late_mass,late_cut,late_square,eval_nil,add_zero]
  simp only [quadFront,returned,eval,List.map_map,Function.comp_def]

#print axioms quadFront_late

theorem left_mass : massRows (bank5.val (0,1)) bank3.val = sideReturned := by decide +kernel
theorem left_linear : linearMasks (bank5.val (0,1)) bank3.val = [] := by decide +kernel

theorem sideFront_left (g0 : Pattern → Cut → ℤ) (g1 : List Bool → ℤ) :
    sideFront (fun p => g0 p (0,0)) =
    runSlots [5,4,3,2] (0,1) (fun p v d => g0 p v + (d:ℤ)*g1 (bits p)) := by
  rw [side_reduce bank5 bank3,left_mass,left_linear,eval_nil,add_zero]
  simp only [sideFront,sideReturned,eval,List.map_map,Function.comp_def]

#print axioms sideFront_left

theorem right_mass : massRows (bank5.val (1,0)) bank3.val = sideReturned := by decide +kernel
theorem right_linear : linearMasks (bank5.val (1,0)) bank3.val = [] := by decide +kernel

theorem sideFront_right (g0 : Pattern → Cut → ℤ) (g1 : List Bool → ℤ) :
    sideFront (fun p => g0 p (0,0)) =
    runSlots [5,4,3,2] (1,0) (fun p v d => g0 p v + (d:ℤ)*g1 (bits p)) := by
  rw [side_reduce bank5 bank3,right_mass,right_linear,eval_nil,add_zero]
  simp only [sideFront,sideReturned,eval,List.map_map,Function.comp_def]

#print axioms sideFront_right

theorem firstByCut_forget (g : Pattern → ℤ) :
    eval firstByCut (fun z => g z.1) = eval costPatterns g := by
  have h := retain (bank9.val (0,0)) bank7.val g
  rw [early_cut,early_cost] at h
  exact h
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
