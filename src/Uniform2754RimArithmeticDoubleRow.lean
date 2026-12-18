import Uniform2754RimArithmeticLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
set_option maxHeartbeats 1500000

def zeroTerm (A : ℕ) (U V W : Curve) : Curve :=
  fun i => (A:ℤ)^2 * U i + 2 * A * V i + W i

def firstTerm (A : ℕ) (U V : Curve) : Curve :=
  fun i => 2 * (A * U i + V i)

def baseTwo (A : ℕ) (U : Curve) (T : Moments) (c : ℕ) (p : Pattern) (z : Cut) : ℤ :=
  dot c (row p c 0) (zeroTerm A U (fun i => T z i 1) (fun i => T z i 2)) +
  dot (c+1) (row p c 1) (firstTerm A U (fun i => T z i 1)) +
  dot (c+2) (row p c 2) U

def slopeTwo (A : ℕ) (U : Curve) (T : Moments) (c : ℕ) (p : Pattern) (z : Cut) : ℤ :=
  dot c (row p c 0) (fun i => -2 * (A * U i + T z i 1)) +
  dot (c+1) (row p c 1) (fun i => -2 * U i)

def squareTwo (U : Curve) (c : ℕ) (s : List Bool) : ℤ :=
  dot c (row (blank s) c 0) U

private theorem split_zero (L : List ℕ) (k : Curve) (A d : ℕ) (U V W : Curve) :
    (L.map fun i => k i * (((A:ℤ)-d)^2 * U i + (2 * ((A:ℤ)-d) * V i + W i))).sum =
    (L.map fun i => k i * zeroTerm A U V W i).sum +
    d * (L.map fun i => k i * (-2 * (A * U i + V i))).sum +
    (d:ℤ)^2 * (L.map fun i => k i * U i).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,ih,zeroTerm]
    ring

private theorem split_one (L : List ℕ) (k : Curve) (A d : ℕ) (U V : Curve) :
    2 * (L.map fun i => k i * (((A:ℤ)-d) * U i + V i)).sum =
    (L.map fun i => k i * firstTerm A U V i).sum +
    d * (L.map fun i => k i * (-2 * U i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [mul_add,ih]
    unfold firstTerm
    ring

theorem contract_two (A : ℕ) (U : Curve) (T : Moments) (hu : ∀ v i, T v i 0 = U i)
    (c : ℕ) (p : Pattern) (z : Cut) (d : ℕ) :
    contract A T p z d c 2 =
    baseTwo A U T c p z + (d:ℤ) * slopeTwo A U T c p z + (d:ℤ)^2 * squareTwo U c (bits p) := by
  simp [contract,show List.range 2 = [0,1] from rfl,show List.range 3 = [0,1,2] from rfl,
    hu,baseTwo,slopeTwo,squareTwo,dot,row,kernel_bits,-neg_mul,-mul_neg]
  rw [split_zero _ (fun i => (kernel p c 0 i:ℤ)) A d U (fun i => T z i 1) (fun i => T z i 2)]
  rw [split_one _ (fun i => (kernel p c 1 i:ℤ)) A d U (fun i => T z i 1)]
  ring

theorem slope_bits (U : Curve) (c : ℕ) (p : Pattern) :
    slope U c (blank (bits p)) = slope U c p := by simp only [slope,dot,row,kernel_bits]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
