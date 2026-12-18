import Uniform2754RimArithmeticLinear
import Uniform2754RimArithmeticScaleFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace Linear
open Pool
set_option maxHeartbeats 1000000

def reduces (hs : List ℕ) :=
  ∀ (g : Pattern → Cut → ℤ) (k : Pattern → ℤ),
    front (fun p => g p (0,0)) k = runSlots hs (0,0) (fun p v d => g p v + (d:ℤ)*k p)

theorem block_one {hs : List ℕ} (red : reduces hs)
    (A : ℕ) (U : Curve) (T : Moments) (hu : ∀ v i, T v i 0 = U i) (c : ℕ) :
    block hs A T (0,0) c 1 =
    step (aggregate massPatterns 0) (aggregate costPatterns 0) (aggregate massPatterns 1)
      A U (fun i => T (0,0) i 1) c := by
  simp only [block,contract_one A U T hu]
  rw [← red (base A U T c) (slope U c)]
  simp only [front,base,eval_add,eval_dot,step]
  exact congrArg (_ + ·) (eval_dot costPatterns 0 c c (fun i => -U i))

theorem numerator_one (c : ℕ) :
    numerator c 1 =
    step (aggregate massPatterns 0) (aggregate costPatterns 0) (aggregate massPatterns 1)
      179 (centerStep centerGuard)
      (step (aggregate massPatterns 0) (aggregate costPatterns 0) (aggregate massPatterns 1)
        56 centerGuard (fun i => guards (0,0) i 1)) c := by
  have h : ∀ v i, later v i 0 = centerStep centerGuard i :=
    center_block [5,4,3,2] rfl 56 guards centerGuard guards_center
  have e := block_one (hs:=[9,8,7,6]) front_early 179 _ _ h c
  have l (i : ℕ) : later (0,0) i 1 = _ :=
    block_one (hs:=[5,4,3,2]) front_late 56 _ _ guards_center i
  simp only [l] at e
  exact e

#print axioms numerator_one
end Linear
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
