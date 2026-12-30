import Uniform2752ReaderTagBlock
import Uniform2752ReaderSelectorDraw

/-! ReaderTagLaw2752 §1. Split just the remaining addresses. The
split is recomputed in each child, so any order learned from the
prefix can be used. An empty split adds only auxiliary data. -/
namespace Uniform2752.Reader.Prep.Block
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {J : Type} [Fintype J] [DecidableEq J] (C : J → Prop) [DecidablePred C]

abbrev Part := {j // C j} → BitVec 256
abbrev Rest := {j // ¬ C j} → BitVec 256

def coordinates (dec : Part C → Draw) (child : ∀ v, (dec v).I → Block (Rest C)) :
    Block (J → BitVec 256) :=
  node (Equiv.piEquivPiSubtypeProd C (fun _ => BitVec 256)) dec child

theorem word_count :
    Fintype.card (Part C) = (2^256 : ℕ) ^ Fintype.card {j // C j} := by
  unfold Part
  rw [Fintype.card_fun,Fintype.card_bitVec]

/-- A projection-first sample and its uniform choice of representative
carry exactly the weight of the specified word. -/
theorem lift_weight {b : ℕ} (hb : 0 < b) (m : ℕ) :
    ((b : ℚ) / m) * (1 / b) = 1 / (m : ℚ) := by
  have nz : (b : ℚ) ≠ 0 := by positivity
  rw [div_eq_mul_inv,one_div,one_div,mul_right_comm,mul_inv_cancel₀ nz,one_mul]

end
end Uniform2752.Reader.Prep.Block
