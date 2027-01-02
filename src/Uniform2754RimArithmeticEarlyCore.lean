import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticStream
import Uniform2754RimArithmeticScaleJobInterface2752
import Uniform2754RimArithmeticScaleThree
import Uniform2754RimArithmeticTwo
import Uniform2754RimArithmeticDefY
import Uniform2754RimArithmeticEndCubic
import Uniform2754RimArithmeticScaleConvolve
import Uniform2754RimArithmeticDoubleCheck
import Uniform2754RimArithmeticDefLater
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
section
section
section
section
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
end

def cubicJobs := literalJobs
def interval := batch cubicJobs cheapWork

theorem cubic_length : cubicJobs.length = 456 := by decide +kernel

theorem cubic_interval : interval 0 456 = later (0,0) 0 3 := by
  have e := all_batches bank5 bank3 56 threeCache.val (0,0) 0 3 456 (le_of_eq
    ((congrArg List.length literalJobs_eq).trans cubic_length))
  rw [literalJobs_eq,← cheapWork_eq] at e
  exact e.trans (congrArg (fun T => block [5,4,3,2] 56 T (0,0) 0 3) threeCache.property)

theorem interval_join (i n m : ℕ) {a b : ℤ}
    (h : interval i n = a) (k : interval (i+n) m = b) : interval i (n+m) = a+b :=
  (batch_add _ _ i n m).trans (congrArg₂ (· + ·) h k)

#print axioms cubic_interval
end

theorem cubicPart0N8 : interval 0 8 = 0xfb5f95277d91b8a1f227789d37132fdd21e4fd85fd16187834278c1534670efd8cf9f27ebebc99d1688ff2a2882d0a5f60f4bedfe9643bfb7bc74e27e153fb25a35e59cd621770da230dcd187eb3da9b5df6aaa5e12489313fb18e61e7b87fecc52696c92305375043f850923827dd6295b0bc3a89c87310587212a46a0defe334362a52c63653b4f8d80fb124a5568cb1870e3eb9300ac90d6c4bd4b736a088d2c43b2e64dbd3513e24b22496a1c81d123ce417c7f5ef70ece4f6dd5f2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

#print axioms cubicPart0N8
end

private theorem step8 : interval 8 32 = (eval% interval 8 32) := by decide +kernel
private theorem step40 : interval 40 32 = (eval% interval 40 32) := by decide +kernel
private theorem step72 : interval 72 32 = (eval% interval 72 32) := by decide +kernel
private theorem step104 : interval 104 32 = (eval% interval 104 32) := by decide +kernel
private theorem step136 : interval 136 32 = (eval% interval 136 32) := by decide +kernel
private theorem step168 : interval 168 32 = (eval% interval 168 32) := by decide +kernel
private theorem step200 : interval 200 32 = (eval% interval 200 32) := by decide +kernel
private theorem step232 : interval 232 32 = (eval% interval 232 32) := by decide +kernel
private theorem step264 : interval 264 32 = (eval% interval 264 32) := by decide +kernel
private theorem step296 : interval 296 32 = (eval% interval 296 32) := by decide +kernel
private theorem step328 : interval 328 32 = (eval% interval 328 32) := by decide +kernel
private theorem step360 : interval 360 32 = (eval% interval 360 32) := by decide +kernel
private theorem step392 : interval 392 32 = (eval% interval 392 32) := by decide +kernel
private theorem step424 : interval 424 32 = (eval% interval 424 32) := by decide +kernel

theorem later03 : later (0,0) 0 3 = 0x5d2a5e7ee51220133f106d11fbd31817903ea58bc850860b06217f42215c8098eec918ea674e214685f87c3da8a407efab26a01a2fdd09cea71a4355f0fd18bcd8ccfe8da98b0c0395de3014a6cc80c23bdcdcf687de82f9aa88342e397d1ce2a487cbe7b6cb35ee38109e9836efe75ac70a68b0d379dcd0fe20398ba332fab44083e46611287bdb9db07303a6aefacf58b1d24ca266dc5f72eb145308c0f50e24147d121866c3769141055e79efb5c314665cc0eab4836b0a94862c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := interval_join 0 424 32 (interval_join 0 392 32 (interval_join 0 360 32 (interval_join 0 328 32 (interval_join 0 296 32 (interval_join 0 264 32 (interval_join 0 232 32 (interval_join 0 200 32 (interval_join 0 168 32 (interval_join 0 136 32 (interval_join 0 104 32 (interval_join 0 72 32 (interval_join 0 40 32 (interval_join 0 8 32 (cubicPart0N8) step8) step40) step72) step104) step136) step168) step200) step232) step264) step296) step328) step360) step392) step424
  exact cubic_interval.symm.trans (h.trans (by decide +kernel))

#print axioms later03
end

def core : Moments := fun z i j =>
  if j = 0 ∧ i ≤ 3 then centerSmall i
  else if j = 1 ∧ i = 0 then 0
  else if z = (0,0) ∧ j = 1 ∧ i ≤ 2 then Linear.v i
  else if z = (0,0) ∧ j = 2 ∧ i ≤ 1 then Linear.w i
  else if z = (0,1) ∧ j = 1 ∧ i = 1 then Linear.side 1
  else if z = (1,0) ∧ j = 1 ∧ i = 1 then Linear.side 1
  else later z i j

theorem core_eq : core = later := by
  funext z i j
  unfold core
  split
  · next h => rw [h.1]; exact (laterCenter03 z i h.2).symm
  split
  · next h => rw [h.1,h.2]; exact (laterZero01 z).symm
  split
  · next h => rw [h.1,h.2.1]; exact Linear.v_later i (by omega)
  split
  · next h => rw [h.1,h.2.1]; exact Linear.w_eq i (by omega)
  split
  · next h => rw [h.1,h.2.1,h.2.2]; exact Linear.side_eq sideFront_left 1 (by decide)
  split
  · next h => rw [h.1,h.2.1,h.2.2]; exact Linear.side_eq sideFront_right 1 (by decide)
  · rfl

def patch (T : Moments) (z : Cut) (h : ℕ) (k : ℤ) : Moments := fun v i j =>
  if v = z ∧ i = 0 ∧ j = h then k else T v i j

theorem patch_eq {T : Moments} (ht : T = later) {z : Cut} {h : ℕ} {k : ℤ}
    (hk : later z 0 h = k) : patch T z h k = later := by
  funext v i j
  unfold patch
  split
  · next e => rw [e.1,e.2.1,e.2.2]; exact hk.symm
  · rw [ht]

def earlyWork (T : Moments) (j : Job) : ℤ :=
  ((List.range 4).map fun f => (Nat.choose 3 f : ℤ) *
    efficientDot j.p f (fun i => fastCombined 179 T j.before j.after i (3-f))).sum

theorem earlyWork_eq (T : Moments) : earlyWork T = work 179 T 0 3 := by
  funext j
  simp only [earlyWork,work,fastCombined_eq,efficientDot_eq,show 3+1 = (4:ℕ) from rfl]

theorem early_sum {T : Moments} (ht : T = later) :
    batch earlyJobs (earlyWork T) 0 456 = numerator 0 3 := by
  have e := all_batches bank9 bank7 179 T (0,0) 0 3 456 (le_of_eq
    ((congrArg List.length earlyJobs_eq).trans earlyJobs_length))
  rw [earlyJobs_eq,← earlyWork_eq] at e
  exact e.trans (congrArg (fun U => block [9,8,7,6] 179 U (0,0) 0 3) ht)

#print axioms core_eq
#print axioms early_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
