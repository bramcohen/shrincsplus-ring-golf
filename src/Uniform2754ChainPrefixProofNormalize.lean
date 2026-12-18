import Alias29ContactsPairCharged
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed
open _root_.Alias29.Radix
variable (u b q k : ℕ) (p : Bool → ℕ) (m d : Mask) (f : Bits 4) (v : Bool)

theorem dropIdle (F : ℕ → ℚ) (l : populationSize k p ≤ q) :
    readPrice q b (matrixPower u b q k p m f v d) F / (radix b:ℚ)^q =
      normalizedPrice m f v d F (factoryGroup k p) u b (factoryPick k p) := by
  let A := populationSize k p
  let N := (16*radix b)^(q-A)
  let T := factoryGroup k p
  let L := factoryPick k p
  let D := degreeOf T u b f m
  let W := units T u b f m L v d
  let S := fun i => N * W i
  have eq (X : ℕ) : matrixPower u b q k p m f v d X = (pack X S D:ℚ) := by
    rw [matrixDrop _ _ _ _ _ _ _ _ _ X l,←factoryMatrix,powerEq]
    have r : pack X S D = N * pack X W D := by
      simp only [pack,S,mul_sum,mul_assoc]
    rw [r]
    simp only [N,A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have bound (i : Evidence T u b f m) : D i < q+1 := by
    have t := shortDegree T u b f m i
    rw [(counts k p).1] at t
    exact lt_of_lt_of_le t (Nat.succ_le_succ l)
  have t := unpackWeighted (pack 1 S D +1) (q+1) S D bound (Nat.lt_succ_self _) F
  simp only [readPrice,extractSum,eq,Nat.floor_natCast,←t,normalizedPrice,integral,(counts k p).1]
  change (∑ i, (S i:ℚ)*F (D i)) / _ / _ = (∑ i, (W i:ℚ)*F (D i)) / _ / _
  have hd : (radix b:ℚ) ≠ 0 := by exact_mod_cast (limits b).1.ne'
  have y : (16:ℚ)^q = 16^(q-A)*16^A := by rw [←pow_add,Nat.sub_add_cancel l]
  have z : (radix b:ℚ)^q = (radix b)^(q-A)*(radix b:ℚ)^A := by rw [←pow_add,Nat.sub_add_cancel l]
  rw [y,z]
  simp only [S,N,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_assoc,←mul_sum,A]
  field_simp
  <;> ring

#print axioms dropIdle
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
