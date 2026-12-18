import Uniform2754OrdinaryHistoryOmitMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

def exitKept (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,maskKept g u k (stencil 7 x) (Partial.due i d m) m C)

theorem exitLimit (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (limitedRow C)) x i g ≤ 72 := by
  apply max_le (by norm_num)
  apply le_trans (sum_le_sum (fun m _ => maskNine hu h hq (stencil 7 x) (Partial.due i d m) m C))
  rw [sum_const,eightMasks,nsmul_eq_mul]
  norm_num

theorem omitExit (hu : Width u) (h : domain 7 g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (limitedRow C)) x i g ≤ exitKept u k d C x i g + 48*err k z := by
  have p : 0 ≤ err k z := errPos hz
  unfold exitKept
  apply max_le (add_nonneg (le_max_left ..) (by positivity))
  apply le_trans (sum_le_sum (fun m _ => omitMask hu h un hq k hz (stencil 7 x) (Partial.due i d m) m C))
  rw [sum_add_distrib,sum_const,eightMasks,nsmul_eq_mul]
  exact add_le_add (le_max_right ..) (by push_cast;exact le_of_eq (by ring))

#print axioms exitLimit
#print axioms omitExit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
