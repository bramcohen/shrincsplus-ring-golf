import ShrinkWindow2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

def weights (b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | (r,w)::ps =>
    let rest := weights b ps
    (w+rest.1, w*b^(19-r)+rest.2)

theorem cut_shifts {b p t s mask : Nat} (ps : List (Nat × Nat))
    (hs : s < 4) (h : Bounded b p t 72)
    (hm : ∀ n, (p >>> (144*n)) &&& mask = p/b^n % b^48)
    (hr : ∀ a ∈ ps, a.1 < 20) :
    (shiftsAcc t p mask s ps).1 = (weights b ps).1*t ∧
    Cut b (19+s) (p*(weights b ps).2) ((weights b ps).1*t) (shiftsAcc t p mask s ps).2 := by
  induction ps with
  | nil => simp only [weights, shiftsAcc, Nat.zero_mul, Nat.mul_zero, true_and]; exact cut_zero b _
  | cons a ps ih =>
    obtain ⟨r,w⟩ := a
    obtain ⟨e,c⟩ := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    have head := cut_scale w (cut_shift (r := r) (hr (r,w) (by simp)) hs h)
    simp only [weights, shiftsAcc, e, Nat.add_mul, Nat.mul_add p, hm, true_and]
    rw [Nat.mul_left_comm p w]
    exact cut_add head c

#print axioms cut_shifts
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
