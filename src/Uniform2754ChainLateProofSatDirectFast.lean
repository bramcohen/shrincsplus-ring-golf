import Uniform2754ChainLateProofSatShortSweep

namespace Uniform2754.DirectKernel.Fast
noncomputable section
set_option maxHeartbeats 1700000
def extract (bits pos v : Nat) :=
  Nat.land (Nat.shiftRight v (Nat.mul bits pos)) (Nat.sub (Nat.shiftLeft 1 bits) 1)
def copies (bits stride mask a b : Nat) : Nat → Nat → Nat
  | 0, w => w
  | j+1, w =>
    let z := copies bits stride mask a b j w
    Nat.land (Nat.add z (Nat.shiftLeft (Nat.add (Nat.mul a (Nat.shiftLeft z bits)) (Nat.mul b z)) stride)) mask

def weights (bits stride square mask h f : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, v =>
    let a := copies bits stride mask f f (Nat.land v 31) 1
    let b := copies bits stride mask h h (Nat.land (Nat.shiftRight v 5) 31) a
    let c := copies bits stride mask (4*h) h (Nat.land (Nat.shiftRight v 10) 1) b
    let d := copies bits stride mask 0 h (Nat.land (Nat.shiftRight v 11) 31) c
    let e := copies bits stride mask (4*h) (4*h) (Nat.land (Nat.shiftRight v 16) 1) d
    Nat.add e (Nat.shiftLeft (weights bits stride square mask h f j (Nat.shiftRight v 17)) square)


theorem extract_eq (b j v : ℕ) : extract b j v = slice b j v := by
  change (v >>> (b*j)) &&& ((1 <<< b)-1) = _
  rw [Nat.shiftLeft_eq,one_mul]
  rfl

def guardBits (bits m : ℕ) := Nat.sub (Nat.shiftLeft 1 (Nat.mul bits (Nat.mul m m))) 1

theorem copies_eq (bits m a b k w : ℕ) :
    copies bits (bits*m) (guardBits bits m) a b k w = pushCopies bits m a b k w := by
  have eq : guardBits bits m = 2^(bits*(m*m))-1 := by
    change (1 <<< (bits*(m*m)))-1 = _
    rw [Nat.shiftLeft_eq,one_mul]
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,pushCopies,ih,eq];rfl

theorem field_eq (v j b : ℕ) (h : j+b ≤ 17) :
    ((v%131072) >>> j) % 2^b = (v >>> j) &&& (2^b-1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  have e : 131072 = 2^j * 2^(17-j) := by rw [←pow_add,Nat.add_sub_of_le (by omega)];decide
  rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

theorem weights_eq (bits m h f G v : ℕ) :
    weights bits (bits*m) (bits*(m*m)) (guardBits bits m) h f G v = packCodes bits m h f G v := by
  induction G generalizing v with
  | zero => rfl
  | succ G ih =>
    rw [weights,packCodes]
    have dig (j b : ℕ) (le : j+b ≤ 17) := field_eq v j b le
    have lo : v % 131072 % 32 = v &&& 31 := by simpa using dig 0 5 (by decide)
    have a : ((v % 131072) >>> 5) % 32 = (v >>> 5) &&& 31 := dig 5 5 (by decide)
    have b : ((v % 131072) >>> 10) % 2 = (v >>> 10) &&& 1 := dig 10 1 (by decide)
    have c : ((v % 131072) >>> 11) % 32 = (v >>> 11) &&& 31 := dig 11 5 (by decide)
    have d : ((v % 131072) >>> 16) % 2 = (v >>> 16) &&& 1 := dig 16 1 (by decide)
    simp only [copies_eq,ih,profileWeight,lo,a,b,c,d]
    rfl

#print axioms weights_eq
end
end Uniform2754.DirectKernel.Fast
