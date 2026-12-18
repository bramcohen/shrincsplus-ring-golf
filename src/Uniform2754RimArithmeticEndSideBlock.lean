import Uniform2754RimArithmeticTwo
import Uniform2754RimArithmeticScaleTiny
import Uniform2754RimArithmeticScaleQuadFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.SideTwo
open Pool Quadratic
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

def sideCosts : Hist Pattern := [
  (frontPattern 761,4),
  (frontPattern 762,4),
  (frontPattern 763,-8),
  (frontPattern 765,-4),
  (frontPattern 766,-4),
  (frontPattern 767,8),
  (frontPattern 971,4),
  (frontPattern 975,-4),
  (frontPattern 979,4),
  (frontPattern 983,-4),
  (frontPattern 987,-8),
  (frontPattern 991,8),
  (frontPattern 1003,-4),
  (frontPattern 1007,4),
  (frontPattern 1011,-4),
  (frontPattern 1015,4),
  (frontPattern 1017,-4),
  (frontPattern 1018,-4),
  (frontPattern 1019,16),
  (frontPattern 1021,4),
  (frontPattern 1022,4),
  (frontPattern 1023,-16),
  (frontPattern 1273,4),
  (frontPattern 1274,4),
  (frontPattern 1275,-8),
  (frontPattern 1277,-4),
  (frontPattern 1278,-4),
  (frontPattern 1279,8),
  (frontPattern 1483,4),
  (frontPattern 1487,-4),
  (frontPattern 1491,4),
  (frontPattern 1495,-4),
  (frontPattern 1499,-8),
  (frontPattern 1503,8),
  (frontPattern 1515,-4),
  (frontPattern 1519,4),
  (frontPattern 1523,-4),
  (frontPattern 1527,4),
  (frontPattern 1529,-4),
  (frontPattern 1530,-4),
  (frontPattern 1531,16),
  (frontPattern 1533,4),
  (frontPattern 1534,4),
  (frontPattern 1535,-16),
  (frontPattern 2651,4),
  (frontPattern 2655,-4),
  (frontPattern 2683,-4),
  (frontPattern 2687,4),
  (frontPattern 2715,4),
  (frontPattern 2719,-4),
  (frontPattern 2747,-4),
  (frontPattern 2751,4),
  (frontPattern 2779,-8),
  (frontPattern 2783,8),
  (frontPattern 2809,-4),
  (frontPattern 2810,-4),
  (frontPattern 2811,16),
  (frontPattern 2813,4),
  (frontPattern 2814,4),
  (frontPattern 2815,-16),
  (frontPattern 2907,-4),
  (frontPattern 2911,4),
  (frontPattern 2939,4),
  (frontPattern 2943,-4),
  (frontPattern 2971,-4),
  (frontPattern 2975,4),
  (frontPattern 3003,4),
  (frontPattern 3007,-4),
  (frontPattern 3019,-4),
  (frontPattern 3023,4),
  (frontPattern 3027,-4),
  (frontPattern 3031,4),
  (frontPattern 3035,16),
  (frontPattern 3039,-16),
  (frontPattern 3051,4),
  (frontPattern 3055,-4),
  (frontPattern 3059,4),
  (frontPattern 3063,-4),
  (frontPattern 3065,4),
  (frontPattern 3066,4),
  (frontPattern 3067,-24),
  (frontPattern 3069,-4),
  (frontPattern 3070,-4),
  (frontPattern 3071,24),
  (frontPattern 3163,4),
  (frontPattern 3167,-4),
  (frontPattern 3195,-4),
  (frontPattern 3199,4),
  (frontPattern 3227,4),
  (frontPattern 3231,-4),
  (frontPattern 3259,-4),
  (frontPattern 3263,4),
  (frontPattern 3291,-8),
  (frontPattern 3295,8),
  (frontPattern 3321,-4),
  (frontPattern 3322,-4),
  (frontPattern 3323,16),
  (frontPattern 3325,4),
  (frontPattern 3326,4),
  (frontPattern 3327,-16),
  (frontPattern 3419,-4),
  (frontPattern 3423,4),
  (frontPattern 3451,4),
  (frontPattern 3455,-4),
  (frontPattern 3483,-4),
  (frontPattern 3487,4),
  (frontPattern 3515,4),
  (frontPattern 3519,-4),
  (frontPattern 3531,-4),
  (frontPattern 3535,4),
  (frontPattern 3539,-4),
  (frontPattern 3543,4),
  (frontPattern 3547,16),
  (frontPattern 3551,-16),
  (frontPattern 3563,4),
  (frontPattern 3567,-4),
  (frontPattern 3571,4),
  (frontPattern 3575,-4),
  (frontPattern 3577,4),
  (frontPattern 3578,4),
  (frontPattern 3579,-24),
  (frontPattern 3581,-4),
  (frontPattern 3582,-4),
  (frontPattern 3583,24)]

theorem left_cost : firstRows (bank5.val (0,1)) bank3.val = sideCosts := by decide +kernel
theorem right_cost : firstRows (bank5.val (1,0)) bank3.val = sideCosts := by decide +kernel

def sideStep (cache : ℕ → CheckedTwo) (m : ℤ) (A : ℕ) (u v w : ℤ) :=
  eval sidePatterns (fun p =>
    let r := rankTwoRead cache p
    (32400:ℤ)^78 * 2025 * u + 2 * (32400:ℤ)^77 * r.y * (A*m+v) +
    (32400:ℤ)^76 * (2 * r.xy * m + r.yy * w)) +
  eval sideCosts (fun p => -2 * (32400:ℤ)^77 * (rankTwoRead cache p).y * m)

theorem sideBlock (cache : ℕ → CheckedTwo) (u : Cut)
    (hm : massRows (bank5.val u) bank3.val = sideReturned)
    (hc : firstRows (bank5.val u) bank3.val = sideCosts)
    {T : Moments} {m : ℤ} (tiny : Tiny T m) (A : ℕ) :
    block [5,4,3,2] A T u 0 2 =
    sideStep cache m A (T (0,0) 0 2) (T (0,0) 1 1) (T (0,0) 2 0) := by
  let g := fun p v => constant02 m A (T v 0 2) (T v 1 1) (T v 2 0) p
  trans affine bank5 bank3 u g (slope02 m)
  · rw [affine_eq]
    unfold block
    change runSlots [5,4,3,2] u _ = runSlots [5,4,3,2] u _
    apply congrArg
    funext p v d
    rw [contract_02 tiny,k00,k011,k021,k022]
    simp only [g,constant02,slope02,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [affine,hm,hc]
    simp only [sideStep,sideReturned,eval,List.map_map,Function.comp_def,
      g,constant02,slope02,rankTwo_eq,rankTwoRead_eq]

def compute (cache : ℕ → CheckedTwo) : ℤ :=
  sideStep cache (2320 * 1020^77) 56 (mixedCache.val (0,0) 0 2)
    (mixedCache.val (0,0) 1 1) (mixedCache.val (0,0) 2 0)

theorem side_eq (cache : ℕ → CheckedTwo) (u : Cut)
    (hm : massRows (bank5.val u) bank3.val = sideReturned)
    (hc : firstRows (bank5.val u) bank3.val = sideCosts) :
    later u 0 2 = compute cache := by
  simp only [compute,mixedCache.property]
  exact sideBlock cache u hm hc tiny_guards 56

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.SideTwo
