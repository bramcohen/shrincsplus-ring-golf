import Uniform2754RimArithmeticStream
import Uniform2754RimArithmeticScaleThree
import Uniform2754RimArithmeticTwo
import Uniform2754RimArithmeticDefY
import Uniform2754RimArithmeticEndCubic
import Uniform2754RimArithmeticScaleConvolve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 60000

def scalar (p : Pattern) (f i : ℕ) : ℕ :=
  match f,i with
  | 0,0 => 32400^78 * 2025
  | 1,1 => 32400^77 * fastYTotal p
  | 2,1 => 32400^76 * (2 * (rankTwo p).xy)
  | 2,2 => 32400^76 * (rankTwo p).yy
  | _,_ => cubicK p f i

theorem scalar_eq (p : Pattern) (f i : ℕ) : scalar p f i = kernel p 0 f i := by
  unfold scalar
  split
  · exact (Quadratic.k00 p).symm
  · rw [Quadratic.k011,fastYTotal_eq,rankTwo_y]
  · exact (Quadratic.k021 p).symm
  · exact (Quadratic.k022 p).symm
  · apply cubicK_eq

def efficientDot (p : Pattern) (f : ℕ) (q : ℕ → ℤ) : ℤ :=
  ((List.range (f+1)).map fun i => if q i = 0 then (0:ℤ) else (scalar p f i:ℤ)*q i).sum

private theorem skip_zero (k : ℕ → ℕ) (q : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map fun i => if q i = 0 then (0:ℤ) else (k i:ℤ)*q i).sum =
    ((List.range n).map fun i => (k i:ℤ)*q i).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases e : q i = 0 <;> simp [e]

theorem efficientDot_eq (p : Pattern) (f : ℕ) (q : ℕ → ℤ) :
    efficientDot p f q = skipDot p 0 f q := by
  have e := skip_zero (scalar p f) q (f+1)
  simp only [scalar_eq] at e
  simp only [efficientDot,scalar_eq,skipDot_eq,dot_eq,Nat.zero_add]
  exact e

def cheapWork (j : Job) : ℤ :=
  ((List.range 4).map fun f => (Nat.choose 3 f : ℤ) *
    efficientDot j.p f (fun i => fastCombined 56 threeCache.val j.before j.after i (3-f))).sum

theorem cheapWork_eq : cheapWork = work 56 threeCache.val 0 3 := by
  funext j
  simp only [cheapWork,work,fastCombined_eq,efficientDot_eq,show 3+1 = (4:ℕ) from rfl]

#print axioms cheapWork_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
