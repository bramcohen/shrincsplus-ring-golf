import Uniform2752InteriorJointMaskSound

/-! JointStride2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def volume (M : MaskIn) (c m : Nat) := M.n * (16*M.n)^(c+m+forced M) * 4^m

theorem volumeFits (K : Consts) (M : MaskIn) (c m : Nat)
    (hn : 0 < M.n) (hc : c < M.k) (hm : m < size K M) :
    volume M c m < 2 ^ stride K M := by
  unfold stride
  refine Nat.lt_of_le_of_lt ?_ Nat.lt_log2_self
  exact Nat.mul_le_mul (Nat.mul_le_mul_left M.n
    (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))

def pairSize (v : Profile) (i : Nat) :=
  let p := v.1.getD i (0,0)
  p.1 + p.2

private theorem linear (a b s : Nat) : a + (b <<< s) ≤ (a+b) * 2^s := by
  rw [Nat.shiftLeft_eq, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide))) _

theorem seedFits (K : Consts) (M : MaskIn) (v : Profile)
    (hn : 0 < M.n) (hk : 0 < M.k) (hs : 0 < size K M)
    (ha : 0 < M.after) (hv : v.2 ≤ M.n)
    (hp : M.force ≠ 0 → pairSize v M.force ≤ 16*M.n) :
    seed K M v < width K M := by
  let B := 2^stride K M
  have hb : 0 < B := Nat.pow_pos (by decide)
  have e : seed K M v ≤ volume M 0 0 * B := by
    simp only [volume, Nat.pow_zero, Nat.mul_one, Nat.zero_add, seed, forced]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul hv
    split
    · rename_i h
      rw [Nat.pow_one]
      exact Nat.le_trans (linear _ _ _) (Nat.mul_le_mul_right B (hp h))
    · rw [Nat.pow_zero, Nat.one_mul]; exact hb
  refine Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt e
    (Nat.mul_lt_mul_of_pos_right (volumeFits K M 0 0 hn hk hs) hb)) ?_
  unfold width
  rw [Nat.pow_mul]
  change B * B ≤ B^(M.after+1)
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right hb (by omega)

#print axioms volumeFits
#print axioms seedFits
end Uniform2752InteriorBandCore.Exact
