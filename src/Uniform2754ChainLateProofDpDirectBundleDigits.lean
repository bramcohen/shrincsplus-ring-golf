import Uniform2754ChainLateProofDpDirectBundle
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
variable {G L : ℕ}

/-- Carry budget for a page of at most 512 continuation groups, each
containing at most six lanes per follower count through load 28. -/
theorem bundleRoom {m vb rb bits : ℕ} {v : Fin G → Fin L → ℕ} {a : Fin L → ℕ → ℕ}
    (ng : G ≤ 512) (nl : L ≤ 174) (space : vb+rb+24 ≤ bits)
    (hv : ∀ h i, v h i ≤ 2^vb) (ha : ∀ j e, e < m → a j e ≤ 2^rb)
    (e : ℕ) (he : e < m) : (∑ h, ∑ i, ∑ j, v h i * a j e) < 2^bits := by
  calc
    _ ≤ ∑ _h : Fin G, ∑ _i : Fin L, ∑ _j : Fin L, (2:ℕ)^vb * 2^rb :=
      sum_le_sum fun h _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
        Nat.mul_le_mul (hv h i) (ha j e he)
    _ = G * (L * (L * (2^vb * 2^rb))) := by simp
    _ ≤ 512 * (174 * (174 * (2^vb * 2^rb))) :=
      Nat.mul_le_mul ng (Nat.mul_le_mul nl (Nat.mul_le_mul_right _ nl))
    _ = (512 * 174 * 174) * 2^(vb+rb) := by rw [pow_add]; ring
    _ < 2^24 * 2^(vb+rb) := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = 2^(vb+rb+24) := by rw [Nat.mul_comm, pow_add (2:ℕ) (vb+rb) 24]
    _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) space

theorem bundleDigit {m bits : ℕ} (v : Fin G → Fin L → ℕ) (a : Fin L → ℕ → ℕ)
    (hl : 0 < L) (small : ∀ e < m, (∑ h, ∑ i, ∑ j, v h i * a j e) < 2^bits)
    (g : Fin G) (e : ℕ) (he : e < m) :
    slice bits e (slice (bits*m) (g.val*L+(L-1))
      (bundle (2^(bits*m)) v * columns (2^(bits*m)) (fun j => encode (2^bits) m (a j)))) =
    ∑ i, v g i * a i e := by
  rw [bundleMatrix _ _ _ _ hl small, slice_eq]
  refine extract _ (by positivity) _ _ ?_ _ he
  intro d hd
  refine lt_of_le_of_lt ?_ (small d hd)
  refine le_trans ?_ (single_le_sum (f := fun h => ∑ i, ∑ j, v h i * a j d)
    (fun _ _ => Nat.zero_le _) (mem_univ g))
  exact sum_le_sum fun i _ => single_le_sum (f := fun j => v g i * a j d)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

#print axioms bundleRoom
#print axioms bundleDigit
end Uniform2754.DirectKernel
