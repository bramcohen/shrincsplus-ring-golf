import Uniform2754CarrierSlotEvaluate

/-! Compare many digits with one subtraction. If the top bit in each
difference digit is clear, adding it to a low digit cannot overflow,
even with an incoming carry from lower positions. -/
namespace Uniform2754.CarrierSlot.Packed
set_option maxHeartbeats 1800000

def limb (B z i : ℕ) := z / B^i % B

theorem limb_and (w x y i : ℕ) :
    limb (2^w) (x &&& y) i = limb (2^w) x i &&& limb (2^w) y i := by
  unfold limb
  rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem high_clear {w v : ℕ} (small : v < 2^(w+1)) (clear : v &&& 2^w = 0) :
    v < 2^w := by
  by_contra! h
  have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h small
  have e := congrArg (fun z : ℕ => z.testBit w) clear
  simp [Nat.testBit_and,b] at e

theorem limb_add {B x y i : ℕ} (pos : 0 < B)
    (small : limb B x i + limb B y i + 1 < B) :
    limb B x i ≤ limb B (x+y) i := by
  unfold limb at *
  rw [Nat.add_div (pow_pos pos i)]
  split
  · rw [Nat.add_mod _ 1, Nat.add_mod (x / B^i) (y / B^i),
      Nat.mod_eq_of_lt (by omega : x/B^i%B + y/B^i%B < B),
      Nat.mod_eq_of_lt (by omega : 1 < B),Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.add_zero,Nat.add_mod,Nat.mod_eq_of_lt (by omega : x/B^i%B + y/B^i%B < B)]
    omega

theorem limb_le {w x y mask i : ℕ} (sm : limb (2^(w+1)) x i < 2^w)
    (le : x ≤ y) (diff : (y-x) &&& mask = 0)
    (hm : limb (2^(w+1)) mask i = 2^w) :
    limb (2^(w+1)) x i ≤ limb (2^(w+1)) y i := by
  have clear : limb (2^(w+1)) (y-x) i &&& 2^w = 0 := by
    rw [← hm,← limb_and,diff]
    simp [limb]
  have bit := high_clear (v:=limb (2^(w+1)) (y-x) i) (Nat.mod_lt _ (by positivity)) clear
  have twice : 2^(w+1) = 2^w+2^w := by rw [pow_succ,Nat.mul_two]
  have h := limb_add (x:=x) (y:=y-x) (i:=i) (B:=2^(w+1)) (by positivity) (by omega)
  rwa [Nat.add_sub_of_le le] at h

#print axioms limb_le
end Uniform2754.CarrierSlot.Packed
