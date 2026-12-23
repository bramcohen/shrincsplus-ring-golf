import Uniform2754IncompleteD1SurvivorField

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below vecDigit digitVec vecBelow digitAdd shiftDigit)

def thinColumn (w n k x : ℕ) := (2^(n*w)+1)^k * (x % 2^(n*w))

theorem thinRead {w n k b x : ℕ} (pad : k+b+1 ≤ w) (src : Below w (2^b) x) :
    Below w (2^(k+b+1)) (thinColumn w n k x) ∧
    ∀ j i : ℕ, i < n → digit w (j*n+i) (thinColumn w n k x) = k.choose j * digit w i x := by
  have trim : Below w (2^b) (x % 2^(n*w)) := by
    rw [←vecDigit]
    exact vecBelow (by omega) (fun i _ => src i)
  have eq : thinColumn w n k x =
      survivorWord w n k x + ((x % 2^(n*w)) <<< ((k*n)*w)) := by
    rw [thinColumn,survivorWord,Nat.shiftLeft_eq,Nat.mul_assoc k,Nat.mul_comm k (n*w),
      pow_mul 2 (n*w) k,Nat.mul_comm (x % _),←Nat.add_mul,Nat.sub_add_cancel]
    exact Nat.pow_le_pow_left (by omega) _
  have cap (d : ℕ) : digit w d (survivorWord w n k x) +
      digit w d ((x % 2^(n*w)) <<< ((k*n)*w)) < 2^(k+b+1) := by
    have a := (survivorRead (by omega : k+b ≤ w) src (n:=n) d).2
    have c := (trim.shift (by positivity) (k*n) d).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : b ≤ k+b))
    rw [pow_succ]
    omega
  have rd := fun d => digitAdd d (fun i => (cap i).trans_le (Nat.pow_le_pow_right (by decide) pad))
  rw [eq]
  refine ⟨fun d => by rw [rd]; exact cap d,?_⟩
  intro j i hi
  rw [rd,survivorField (by omega) src j i hi,shiftDigit]
  rcases lt_trichotomy j k with lt|rfl|gt
  · have h := Nat.mul_le_mul_right n (show j+1 ≤ k from lt)
    rw [Nat.succ_mul] at h
    rw [if_pos lt,if_neg (by omega),add_zero]
  · rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,zero_add,
      Nat.choose_self,one_mul,←vecDigit]
    exact digitVec (fun t _ => (src t).trans_le (Nat.pow_le_pow_right (by decide) (by omega : b ≤ w))) hi
  have h := Nat.mul_le_mul_right n (show k+1 ≤ j from gt)
  rw [Nat.succ_mul] at h
  rw [if_neg (by omega),if_pos (by omega),Uniform2754.SideEval.Wide.digitHigh
    (Nat.mod_lt _ (by positivity)) (by omega),Nat.choose_eq_zero_of_lt gt,zero_mul,zero_add]

#print axioms thinRead
end Uniform2754.D1.Fresh
