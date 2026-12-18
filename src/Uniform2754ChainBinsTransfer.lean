import Uniform2754SmallMasks
import Uniform2754ChainBinsShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Packed Uniform2754.Small.Digits
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem resultShape (u b k t l r : ℕ) :
    Uniform2754.Small.Digits.result u b k t l r =
      Uniform2754.Small.Digits.result (rowWidth (shape u b)) (rowBlock (shape u b)) k t l r := by
  obtain ⟨p,q,r',s⟩ := param u b
  have c : Paths.cnt b = Paths.cnt (rowBlock (shape u b)) := by
    funext x y z w
    simp only [Paths.cnt,Paths.chunk,Paths.packed,p,r']
  have g : quick b = quick (rowBlock (shape u b)) := by
    funext a v
    simp only [quick,Paths.restrictTo,Paths.visits,c,q]
  have h : Paths.quickDiff b = Paths.quickDiff (rowBlock (shape u b)) := by
    have a : Paths.amountAt b = Paths.amountAt (rowBlock (shape u b)) := by
      funext f x y z w
      simp only [Paths.amountAt,c,q]
    funext f x y z w
    simp only [Paths.quickDiff,a]
  have o : maskedOne b = maskedOne (rowBlock (shape u b)) := by
    funext a m v c y x
    simp only [maskedOne,g]
  have v (m : ℕ) (t : Uniform2754.ChainMask.Quad) :
      nine u b r m t = nine (rowWidth (shape u b)) (rowBlock (shape u b)) r m t := by
    simp only [nine,three,masked,choices,o,s]
  have z (m : ℕ) (d : Bool) : side u b k t l r m d =
      side (rowWidth (shape u b)) (rowBlock (shape u b)) k t l r m d := by
    simp only [side,scan,maskValue,byTime,allTimes,weightedBins,v,h,p,q]
  simp only [Uniform2754.Small.Digits.result,z]

#print axioms resultShape
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
