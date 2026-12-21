import Uniform2754ChainRepairGapPacketRead

namespace Uniform2754.Packet
open Polynomial Small.Packed
noncomputable section
set_option maxHeartbeats 2000000

structure Spec where
  bits : ℕ
  stride : ℕ
  degree : ℕ
  maxWeight : ℕ

namespace Spec
variable (t : Spec)

def base := 2^t.bits
def width := (t.degree+1)*t.stride
def mask := (1 <<< (t.bits*t.width))-1

def advance (x y mask : ℕ) (a b w : ℕ) :=
  a + (((b + ((b*w) <<< y)) <<< x) &&& mask)

structure Valid (c z : ℕ) (p : ℕ[X]) : Prop where
  safe : Safe t.stride t.maxWeight c p
  packet : z ≡ p.eval t.base [MOD t.base^t.width]

variable {t} {c d a b w : ℕ} {p q : ℕ[X]}
theorem Valid.zero : t.Valid 0 0 0 :=
  ⟨safe_zero, by rw [eval_zero]⟩

theorem Valid.one : t.Valid 1 1 1 :=
  ⟨safe_one, by rw [eval_one]⟩

theorem Valid.step (u : t.Valid c a p) (v : t.Valid d b q) (hw : w ≤ t.maxWeight) :
    t.Valid (c+d) (advance t.bits (t.bits*t.stride) t.mask a b w)
      (p + edge t.stride w q) := by
  refine ⟨u.safe.add (v.safe.edge hw), ?_⟩
  rw [advance,mask,edge]
  simp only [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  simp only [pow_mul]
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_pow]
  apply u.packet.add
  have e := (v.packet.add ((v.packet.mul_right w).mul_right (t.base^t.stride))).mul_right t.base
  unfold Nat.ModEq base at e ⊢
  rw [Nat.mod_mod]
  exact e

theorem Valid.upper (h : t.Valid c a p)
    (fits : c*(1+t.width*t.maxWeight)^t.degree < t.base)
    {k d : ℕ} (hk : k < t.stride) (hd : d ≤ t.degree) :
    limb t.base a (k+t.stride*d) = p.coeff (k+t.stride*d) := by
  refine h.safe.read (D:=t.degree) fits h.packet ?_
  rw [Nat.succ_mul,mul_comm t.stride d]
  have := Nat.mul_le_mul_right t.stride hd
  omega

#print axioms Valid.step
#print axioms Valid.upper
end Spec
end
end Uniform2754.Packet
