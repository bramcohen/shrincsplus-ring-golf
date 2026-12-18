import Uniform2754WorkerCoverPack
namespace Uniform2754.EndCoverDP.Pack

-- The same budget bounds both a digit and the scaled sum of all lower digits.
def Rep (k z d w : ℕ) : Prop :=
  d ≤ w ∧ ∃ l : ℕ, l * B ≤ w * B^k ∧ z ≡ l + B^k*d [MOD B^(k+1)]

variable {k z d w y e v : ℕ}

theorem Rep.zero (k w : ℕ) : Rep k 0 0 w :=
  ⟨by omega, 0, by simp, by simp [Nat.ModEq]⟩

theorem Rep.weaken (h : Rep k z d w) (hw : w ≤ v) : Rep k z d v := by
  obtain ⟨hd,l,hl,hz⟩ := h
  exact ⟨hd.trans hw,l,hl.trans (Nat.mul_le_mul_right _ hw),hz⟩

theorem Rep.add (h : Rep k z d w) (g : Rep k y e v) :
    Rep k (z+y) (d+e) (w+v) := by
  obtain ⟨hd,l,hl,hz⟩ := h
  obtain ⟨he,m,hm,hy⟩ := g
  refine ⟨Nat.add_le_add hd he,l+m,?_,?_⟩
  · rw [add_mul, add_mul]
    exact Nat.add_le_add hl hm
  · convert hz.add hy using 1
    ring

theorem Rep.scale (h : Rep k z d w) (a : ℕ) : Rep k (a*z) (a*d) (a*w) := by
  obtain ⟨hd,l,hl,hz⟩ := h
  refine ⟨Nat.mul_le_mul_left _ hd,a*l,?_,?_⟩
  · simpa only [mul_assoc] using Nat.mul_le_mul_left a hl
  · convert hz.mul_left a using 1
    ring

theorem Rep.shift (h : Rep k z d w) : Rep (k+1) (B*z) d w := by
  obtain ⟨hd,l,hl,hz⟩ := h
  refine ⟨hd,B*l,?_,?_⟩
  · rw [pow_succ, ← mul_assoc, mul_comm B l]
    exact Nat.mul_le_mul_right _ hl
  · rw [pow_succ' B (k+1), pow_succ' B k, mul_assoc B, ← mul_add]
    simpa only [pow_succ' B k] using hz.mul_left' B

theorem Rep.shift_zero (z w : ℕ) : Rep 0 (B*z) 0 w := by
  refine ⟨by omega,0,by simp,?_⟩
  simp [Nat.ModEq]

theorem Rep.reduce (h : Rep k z d w) (hk : k < 78) : Rep k (z % modulus) d w := by
  obtain ⟨hd,l,hl,hz⟩ := h
  exact ⟨hd,l,hl, ((Nat.mod_modEq z modulus).of_dvd (pow_dvd_pow B hk)).trans hz⟩

def budget (c k : ℕ) := 65536^c * 16^k

theorem budget_lt {c : ℕ} (hc : c ≤ 2) (hk : k < 78) : budget c k < B := by
  have h : budget c k ≤ budget 2 77 := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hc) (Nat.pow_le_pow_right (by decide) (by omega))
  exact h.trans_lt (by decide +kernel)

def digit (k z : ℕ) := z % B^(k+1) / B^k

theorem Rep.digit_eq (h : Rep k z d w) (hw : w < B) : digit k z = d := by
  obtain ⟨hd,l,hl,hz⟩ := h
  have hb : 0 < B := by decide +kernel
  have hp := pow_pos hb k
  have hlow : l < B^k := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le B)
    rw [mul_comm (B^k)]
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_right hw hp)
  have ht : l + B^k*d < B^(k+1) := by
    rw [pow_succ]
    exact (Nat.add_lt_add_right hlow _).trans_le (by
      rw [add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (hd.trans_lt hw))
  unfold digit
  rw [show z % B^(k+1) = _ from hz, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlow, zero_add]

end Uniform2754.EndCoverDP.Pack
