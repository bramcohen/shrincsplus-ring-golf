import Uniform2754OrdinaryHistoryScalarMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

theorem eightMasks : ∀ d : Fin 4,(Partial.missing d).card = 8 := by decide +kernel

def scalarExit (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => min (72*scalar (Fintype.card H))
    (max 0 (∑ m ∈ Partial.missing d,oneMask g u k z (stencil 7 x) (Partial.due i d m) m C))

theorem scalarCompare (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (capped C)) x i g ≤ scalarExit u k z d C x i g := by
  apply le_min
  · apply max_le
    · exact mul_nonneg (by norm_num) (scalarPos _)
    apply le_trans (sum_le_sum (fun m _ => oneCap hu h hq (stencil 7 x) (Partial.due i d m) m C))
    rw [sum_const,eightMasks,nsmul_eq_mul]
    exact le_of_eq (by push_cast;ring)
  exact max_le_max le_rfl (sum_le_sum fun m _ => oneBound hu h hq k hz _ _ m C)

def scalarRaw (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) :=
  clipped u 7 (scalarExit u k z d C) k z (72*scalar (Fintype.card H))

theorem scalarBound (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) :
    Witness.maskedRaw u d (costRows u (capped C)) ≤ scalarRaw u k z d C := by
  have p : 0 ≤ 72*scalar (Fintype.card H) := mul_nonneg (by norm_num) (scalarPos _)
  have lim (i : Bool) (v : H → Status) (_ : domain (7:Fin 11).val v) :
      (avg fun f => scalarExit u k z d C f i v) ≤ 72*scalar (Fintype.card H) := by
    rw [← avgConst (A:=Bits 4) (72*scalar (Fintype.card H))]
    exact avgMono (fun _ => min_le_left ..)
  apply le_trans _ (rawBound (b:=7) (Y:=scalarExit u k z d C) k hz hu hq p lim)
  unfold Witness.maskedRaw normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rollCompare (b:=7) (fun _ h x i => scalarCompare hu h hq k hz d C x i) _ le_rfl
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms scalarBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
