import Uniform2754IncompleteD1Lane
import Uniform2754IncompleteSideEligibility
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Each mask selects the rows where a given multiplier bit is set. -/
def fieldScale : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | b+1, mask, x => (x &&& mask 0) + 2 * fieldScale b (fun i => mask (i+1)) x

def fieldMasks (w b : ℕ) (mask f : ℕ → ℕ) :=
  ∀ j < b, ∀ i, digit w i (mask j) = if f i / 2^j % 2 = 1 then 2^w-1 else 0

theorem fieldScaleEq {w b : ℕ} {mask f : ℕ → ℕ} (m : fieldMasks w b mask f)
    (lim : ∀ i, f i < 2^b) (x : ℕ) (room : ∀ i, f i * digit w i x < 2^w) (i : ℕ) :
    digit w i (fieldScale b mask x) = f i * digit w i x := by
  induction b generalizing mask f i with
  | zero =>
    have z : f i = 0 := by have h := lim i; rw [pow_zero] at h; omega
    simp [fieldScale,z]
  | succ b ih =>
    let g := fun i => f i / 2
    have next : fieldMasks w b (fun j => mask (j+1)) g := by
      intro j hj k
      rw [m _ (Nat.succ_lt_succ hj)]
      simp only [g,Nat.div_div_eq_div_mul,pow_succ']
    have less (k) : g k < 2^b := by
      have h := lim k
      rw [pow_succ] at h
      unfold g
      omega
    have recEq := ih next less (fun k => lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.div_le_self _ 2)) (room k))
    have eq (k : ℕ) :
        digit w k (x &&& mask 0) + 2 * digit w k (fieldScale b (fun j => mask (j+1)) x) =
          f k * digit w k x := by
      rw [digitLand,m 0 (by omega),pow_zero,Nat.div_one,recEq]
      have h : f k = f k % 2 + 2 * g k := (Nat.mod_add_div _ 2).symm
      conv => rhs; rw [h,add_mul,mul_assoc]
      rcases (show f k % 2 = 0 ∨ f k % 2 = 1 by omega) with he|he
      · simp [he]
      · rw [he,if_pos rfl,Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (show digit w k x < 2^w from Nat.mod_lt _ (by positivity)),one_mul]
    rw [fieldScale,affineLane (fun k => (eq k).trans_lt (room k)),eq]

#print axioms fieldScaleEq
end Uniform2754.SideEval.Wide.Thinning
