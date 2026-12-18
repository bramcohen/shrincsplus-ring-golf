import Uniform2754SmallWidenStep
namespace Uniform2754.Small.Widen
open Finset _root_.Alias29.Radix ChainCompact
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 240000

def fast (z : ℕ) :=
  let a := z % 2^(480*128)
  let b := step a 64 1
  let c := step b 32 2
  let d := step c 16 4
  let e := step d 8 8
  let f := step e 4 16
  let g := step f 2 32
  step g 1 64 % 2^(1536*66)

theorem trim (bits x k n : ℕ) :
    End.assemble bits (fieldAt 480 x) (k+n) % 2^(bits*k) =
    End.assemble bits (fieldAt 480 x) k % 2^(bits*k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,End.assemble,Nat.shiftLeft_eq,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.mul_le_mul_left bits
      (Nat.le_add_right k n))) _),add_zero,Nat.mod_mod,ih]

theorem fast_eq (z : ℕ) : fast z = End.assemble 1536 (fieldAt 480 z) 66 := by
  have h : z % 2^(480*128) = stage z 128 1 := by
    simp only [stage,encode,sum_range_one,fieldAt,mul_zero,Nat.shiftRight_zero,pow_zero,mul_one]
  have pass (d n v : ℕ) (e : v = stage z (2*d) n) : step v d n = stage z d (2*n) :=
    by rw [e,step_eq]
  have r := pass 1 64 _ (pass 2 32 _ (pass 4 16 _ (pass 8 8 _ (pass 16 4 _ (pass 32 2 _
    (pass 64 1 _ h))))))
  have endEq : stage z 1 128 = End.assemble 1536 (fieldAt 480 z) 128 := by
    rw [End.assemble_eq];rfl
  have fit := End.fit 1536 66 (fieldAt 480 z) (fun i => lt_of_lt_of_le
    (Nat.mod_lt _ (by decide : 0 < 2^480)) (by decide))
  exact (congrArg (fun a => a % 2^(1536*66)) (r.trans endEq)).trans
    ((trim 1536 z 66 62).trans (Nat.mod_eq_of_lt fit))
#print axioms fast_eq
end Uniform2754.Small.Widen
