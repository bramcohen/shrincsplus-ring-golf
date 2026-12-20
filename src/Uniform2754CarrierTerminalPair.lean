import Uniform2754CarrierTerminalStep
import Uniform2754CarrierTerminalBasis

/-! Two applications of the same rank bound suffice for the terminal
pair. Each transition multiplies the common denominator by 2^512. -/
namespace Uniform2754.CarrierTerminal
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

variable {α : Type*} [Fintype α]

def start (v : Invoice) (ρ : ℕ → ℕ) (m : ℕ) : Fare :=
  fun i l r => ∑ a ∈ range (i+1), ∑ b ∈ range (l+1),
    ((i.choose a : ℚ) * l.choose b * fee v a b) *
      ((power ρ (l-b) (m+r) * (l-b).factorial : ℕ) : ℚ)

def base (v : Invoice) (ρ : ℕ → ℕ) (m : ℕ) : Coeff :=
  fun i l r => initial v (power ρ) i l (m+r)

def middle (size : α → ℕ) (R : Ranks α) (v : Invoice) (ρ : ℕ → ℕ) : Coeff :=
  fun i l m => step size R (base v ρ m) i l

def result (size : α → ℕ) (R : Ranks α) (v : Invoice) (ρ : ℕ → ℕ) :=
  step size R (middle size R v ρ)

def realMiddle (size : α → ℕ) (W : Weights α) (v : Invoice) (ρ : ℕ → ℕ) : Fare :=
  fun i l m => transition size W (start v ρ m) i l

theorem base_upper (H : ℕ) (v : Invoice) (ρ : ℕ → ℕ) (m : ℕ) :
    Upper H denominator (start v ρ m) (base v ρ m) :=
  fun i l _ r _ => (initial_eq v (power ρ) i l (m+r)).le

theorem pair_le {H : ℕ} {size : α → ℕ} {W : Weights α} {R : Ranks α}
    (sz : ∀ a, size a ≤ 4) (rk : RankBound H W R)
    (v : Invoice) (ρ : ℕ → ℕ) (k h : ℕ) (fit : k+h ≤ H)
    (cap : ℕ) (paid : result size R v ρ k h ≤ cap * denominator * 2^928) :
    transition size W (realMiddle size W v ρ) k h ≤
      (h.factorial : ℚ) * ((cap : ℚ) / 2^96) := by
  have up : Upper H (2^512*denominator) (realMiddle size W v ρ) (middle size R v ρ) :=
    fun i l hi m _ => step_le sz rk (base_upper H v ρ m) i l hi
  have bound := step_le sz rk up k h fit
  have pos : 0 < (↑(2^512*(2^512*denominator) : ℕ) : ℚ) := by unfold denominator; positivity
  apply le_of_mul_le_mul_right _ pos
  refine bound.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℚ) |>.mpr paid) (Nat.cast_nonneg h.factorial)).trans_eq ?_)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

#print axioms pair_le
end
end Uniform2754.CarrierTerminal
