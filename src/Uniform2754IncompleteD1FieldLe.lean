import Uniform2754IncompleteSideDigitVec
import Uniform2754IncompleteD1Lane
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- A spare bit in each field makes an ordinary subtraction a
simultaneous comparison. A borrow would set a spare bit. -/
def fieldsLe (w n x y : ℕ) :=
  Nat.ble x y && guard w n (w-1) x && guard w n (w-1) (y-x)

theorem fieldsLeSound {w n x y : ℕ} (hw : 0 < w) (h : fieldsLe w n x y = true) (i : ℕ) :
    digit w i x ≤ digit w i y := by
  simp only [fieldsLe,Bool.and_eq_true,Nat.ble_eq,guardIff hw (Nat.sub_le w 1)] at h
  have room (j : ℕ) : digit w j x + digit w j (y-x) < 2^w := by
    have a := h.1.2.2 j
    have b := h.2.2 j
    have e : 2^w = (2:ℕ)^(w-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hw]
    omega
  have e := digitAdd i room
  rw [Nat.add_sub_of_le h.1.1] at e
  rw [e]
  exact Nat.le_add_right _ _

theorem scaledLe {w n x y c : ℕ} (hw : 0 < w) (h : fieldsLe w n x (c*y) = true)
    (small : ∀ i, c * digit w i y < 2^w) (i : ℕ) :
    digit w i x ≤ c * digit w i y := by
  rw [←scaleLane small]
  exact fieldsLeSound hw h i

#print axioms scaledLe
end Uniform2754.SideEval.Wide.Thinning
