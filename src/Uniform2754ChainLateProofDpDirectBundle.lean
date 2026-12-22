import Uniform2754ChainLateProofDpDirectKernel

namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
variable {G L : ℕ}

/-- The rate vector is shared by every group. Adjacent continuation vectors
occupy consecutive intervals of length L without gaps. -/
def bundle (R : ℕ) (v : Fin G → Fin L → ℕ) :=
  ∑ g, ∑ i, v g i * R^(g.val*L+i.val)

theorem alignment (g h : Fin G) (i j : Fin L) :
    h.val*L+i.val+(L-1-j.val) = g.val*L+(L-1) ↔ h = g ∧ j = i := by
  constructor
  · intro eq
    have hg : h.val = g.val := by
      rcases lt_trichotomy h.val g.val with a|a|a
      · have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a)
        rw [Nat.succ_mul] at b
        omega
      · exact a
      · have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt a)
        rw [Nat.succ_mul] at b
        omega
    rw [hg] at eq
    exact ⟨Fin.ext hg, Fin.ext (by omega)⟩
  rintro ⟨rfl,rfl⟩
  omega

theorem bundleMiddle {R : ℕ} (v : Fin G → Fin L → ℕ) (a : Fin L → ℕ) (hl : 0 < L)
    (small : (∑ h, ∑ i, ∑ j, v h i * a j) < R) (g : Fin G) :
    unpack R (bundle R v * columns R a) (g.val*L+(L-1)) = ∑ i, v g i * a i := by
  let w := fun p : Fin G × Fin L × Fin L => v p.1 p.2.1 * a p.2.2
  let d := fun p : Fin G × Fin L × Fin L => p.1.val*L+p.2.1.val+(L-1-p.2.2.val)
  have eq : bundle R v * columns R a = pack R w d := by
    unfold bundle columns pack
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [w,d,pow_add]
    ring
  have cap (h : Fin G) : h.val*L+L ≤ G*L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L h.isLt
  rw [eq, recover R w d (G*L+L) (fun p => by have := cap p.1; unfold d; omega)
    (by simp only [Fintype.sum_prod_type]; exact small) _ (by have := cap g; omega)]
  unfold atDegree
  rw [sum_filter]
  simp only [Fintype.sum_prod_type,d,w,alignment,ite_and]
  rw [sum_eq_single g]
  · simp
  · intro h _ ne
    simp [ne]
  · simp

theorem bundleMatrix (bits m : ℕ) (v : Fin G → Fin L → ℕ) (a : Fin L → ℕ → ℕ)
    (hl : 0 < L) (small : ∀ e < m, (∑ h, ∑ i, ∑ j, v h i * a j e) < 2^bits) (g : Fin G) :
    slice (bits*m) (g.val*L+(L-1))
      (bundle (2^(bits*m)) v * columns (2^(bits*m)) (fun j => encode (2^bits) m (a j))) =
    encode (2^bits) m (fun e => ∑ i, v g i * a i e) := by
  have expand (h : Fin G) (i j : Fin L) : v h i * encode (2^bits) m (a j) =
      ∑ e ∈ range m, v h i * a j e * (2^bits)^e := by
    simp only [encode, mul_sum, mul_assoc]
  rw [slice_eq, bundleMiddle _ _ hl]
  · simp only [expand]
    simp only [encode, sum_mul]
    rw [sum_comm]
  · simp only [expand]
    simp_rw [show ∀ h i, (∑ j, ∑ e ∈ range m, v h i * a j e * (2^bits)^e) =
      ∑ e ∈ range m, ∑ j, v h i * a j e * (2^bits)^e from fun _ _ => sum_comm]
    simp_rw [show ∀ h, (∑ i, ∑ e ∈ range m, ∑ j, v h i * a j e * (2^bits)^e) =
      ∑ e ∈ range m, ∑ i, ∑ j, v h i * a j e * (2^bits)^e from fun _ => sum_comm]
    rw [sum_comm, pow_mul]
    simp only [← sum_mul]
    exact encode_lt small

#print axioms bundleMatrix
end Uniform2754.DirectKernel
