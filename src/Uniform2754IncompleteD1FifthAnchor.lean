import Uniform2754IncompleteD1FifthBill
import Uniform2754IncompleteD1FifthTable
import Uniform2754IncompleteD1SingleProfile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (singleCap)
set_option Elab.async false

theorem fifthChecked {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (z : ℕ × ℕ) (hz : z.1 ≤ 28) :
    anchorCost rankPrice ⟨u,28,5⟩ z ≤ (singleCap (fifthData u) z : ℚ) / 2^256 := by
  rcases z with ⟨a,b⟩
  change a ≤ 28 at hz
  refine (jumpAnchor (r:=⟨u,28,5⟩) le_rfl hu (by decide : 5 ≤ (27:ℕ))
    (by decide : 4 ≤ (5:ℕ)) (a,b)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [fifthEval (by dsimp; omega) (by dsimp; omega) rfl le_rfl a b hz]
  simp only [singleCap,hz,true_and]
  have price := fifthEntry (fifthTable hu) a (Nat.lt_succ_of_le hz)
  have cap : (fifthTotalCost u 28 a : ℚ) / 2^202 / (Nat.factorial 28 : ℚ) ≤
      (_root_.Uniform2754.SideEval.Wide.digit 272 a (fifthData u) : ℚ) := by
    rw [←price,fifthCost,div_div,←Nat.cast_ofNat (R:=ℚ) (n:=2),←Nat.cast_pow,←Nat.cast_mul]
    exact ceilDiv_bound _ (by positivity)
  by_cases h : a = 0
  · subst a
    rw [fifthZero hu] at cap
    split_ifs <;> simp only [fifthZero hu,Nat.cast_zero,zero_div,le_refl] at cap ⊢ <;> exact cap
  rw [min_eq_right (by omega : 1 ≤ a)]
  split
  · exact cap
  simp

#print axioms fifthChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
