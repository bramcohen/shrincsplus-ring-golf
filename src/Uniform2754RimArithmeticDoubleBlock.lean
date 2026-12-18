import Uniform2754RimArithmeticDoubleRow
import Uniform2754RimArithmeticScaleQuadFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 1500000

def sideReduces (z : Cut) :=
  ∀ (g : Pattern → Cut → ℤ) (k : List Bool → ℤ),
    sideFront (fun p => g p (0,0)) = runSlots [5,4,3,2] z
      (fun p v d => g p v + (d:ℤ) * k (bits p))

def sideStep (K F : Matrix) (A : ℕ) (U V : Curve) (c : ℕ) :=
  dot c (K c) (fun i => A * U i + V i) + dot (c+1) (F c) U

theorem later_side {z : Cut} (red : sideReduces z) (c : ℕ) :
    later z c 1 = sideStep (aggregate sidePatterns 0) (aggregate sidePatterns 1)
      56 centerGuard (fun i => guards (0,0) i 1) c := by
  have e := red (base 56 centerGuard guards c) (fun s => slope centerGuard c (blank s))
  simp only [slope_bits] at e
  simp only [later,block,contract_one _ _ _ guards_center]
  rw [← e]
  simp only [sideFront,base,eval_add,eval_dot,sideStep]

def quadReduces (hs : List ℕ) :=
  ∀ (g k : Pattern → Cut → ℤ) (s : List Bool → ℤ),
    quadFront (fun p => g p (0,0)) k =
    runSlots hs (0,0) (fun p v d => g p v + (d:ℤ)*k p v + (d:ℤ)^2*s (bits p))

def twoStep (K F G D E : Matrix) (A : ℕ) (U V W L R : Curve) (c : ℕ) :=
  dot c (K c) (zeroTerm A U V W) +
  dot (c+1) (F c) (firstTerm A U V) +
  dot (c+2) (G c) U +
  (dot c (E c) (fun i => -2 * (L i + R i - 2 * V i)) +
   dot (c+1) (D c) (fun i => -2 * U i))

def CutMoment (E : Matrix) (c : ℕ) :=
  ∀ (i : ℕ) (g : Cut → ℤ),
    eval firstByCut (fun z => (kernel z.1 c 0 i : ℤ) * g z.2) =
    E c i * (g (0,1) + g (1,0) - 2 * g (0,0))

theorem first_column (E : Matrix) (c : ℕ) (he : CutMoment E c)
    (A : ℕ) (U : Curve) (T : Moments) :
    eval firstByCut (fun z => dot c (row z.1 c 0) (fun i => -2 * (A * U i + T z.2 i 1))) =
    dot c (E c) (fun i => -2 * (T (0,1) i 1 + T (1,0) i 1 - 2 * T (0,0) i 1)) := by
  simp only [dot,eval_map_sum,row]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [he i (fun z => -2 * (A * U i + T z i 1))]
  ring

theorem block_two {hs : List ℕ} (red : quadReduces hs) (E : Matrix)
    (A : ℕ) (U : Curve) (T : Moments) (hu : ∀ z i, T z i 0 = U i)
    (c : ℕ) (he : CutMoment E c) :
    block hs A T (0,0) c 2 =
    twoStep (aggregate massPatterns 0) (aggregate massPatterns 1)
      (aggregate massPatterns 2) (aggregate costPatterns 1) E A U
      (fun i => T (0,0) i 1) (fun i => T (0,0) i 2)
      (fun i => T (0,1) i 1) (fun i => T (1,0) i 1) c := by
  simp only [block,contract_two A U T hu]
  rw [← red (baseTwo A U T c) (slopeTwo A U T c) (squareTwo U c)]
  simp only [quadFront,baseTwo,slopeTwo,eval_add,eval_dot,twoStep,first_column E c he]
  rw [firstByCut_forget (fun p => dot (c+1) (row p c 1) (fun i => -2 * U i)),eval_dot]

#print axioms block_two
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
