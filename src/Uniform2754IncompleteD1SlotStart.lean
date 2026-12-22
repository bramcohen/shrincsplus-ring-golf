import Uniform2754IncompleteD1SlotSeed
import Uniform2754IncompleteD1JumpRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (slotNorm)
set_option Elab.async false

theorem seedFitsMono {r : Row} {b w : ℕ} (ok : seedFits r b = true) (pad : b ≤ w) :
    seedFits r w = true := by
  simp only [seedFits,List.all_eq_true,decide_eq_true_eq] at ok ⊢
  exact fun c hc k hk => (ok c hc k hk).trans_le (Nat.pow_le_pow_right (by decide) pad)

def slotValue (r : Row) (w : ℕ) (x : ℕ → ℕ) (f : State → ℚ) :=
  (∑ k ∈ range (r.lanes+1), ∑ c ∈ range (r.lanes+1),
    (digit w c (x k) : ℚ) / (r.lanes-c).factorial * f (jumpOut r c k)) / r.lanes.factorial

theorem slotStart {r : Row} {w : ℕ} (ok : seedFits r w = true) (f : State → ℚ) :
    jumpMatrix r f = slotValue r w (slotSeed r w) f := by
  rw [jumpMatrix,matrixEval,slotValue,sum_comm]
  apply congrArg (· / (r.lanes.factorial:ℚ))
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro c hc
  have nz : ((r.lanes-c).factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [seedDigit ok k c (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hc)),
    slotNorm,Nat.cast_mul,mul_div_cancel_left₀ _ nz]
  rfl

theorem slotAnchor {r : Row} {w : ℕ} (ok : seedFits r w = true) (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤
      slotValue r w (slotSeed r w) (unrestricted rankPrice r z (r.last-3)) / 2^256 := by
  rw [←slotStart ok]
  exact jumpAnchor hq hu short last z

#print axioms slotAnchor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
