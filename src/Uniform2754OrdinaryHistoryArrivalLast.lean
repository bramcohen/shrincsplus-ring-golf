import Uniform2754OrdinaryHistoryArrivalExit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {g : H → Status}
    {z : ℚ} {m : Mask} {C : RowCost H}

def endFee (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,perMask g u k z (stencil 7 x) (Partial.due i d m) m C)

theorem exitCompare (hu : Width u) (h : domain 7 g) (k : ℕ) (hz : 1 ≤ z)
    (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u C) x i g ≤ endFee u k z d C x i g :=
  max_le_max le_rfl (sum_le_sum fun m _ => maskBound hu h k hz _ _ m C)

theorem rollCompare {b : Fin 11} {Y Y' : Bits 4 → Cut.Bill H}
    (low : ∀ g,domain b.val g → ∀ x i,Y x i g ≤ Y' x i g)
    (a : ℕ) (ha : a ≤ b.val) (i s : Bool) (g : H → Status) (h : domain (b.val-a) g) :
    roll u b Y a i s g ≤ roll u b Y' a i s g := by
  induction a generalizing i s g with
  | zero => exact avgMono (fun x => low g h x i)
  | succ a ih =>
    rw [roll,roll]
    apply avgMono
    intro f
    rw [linear,linear,restrictFee h,restrictFee (F:=roll u b Y' a) h]
    apply increase (u:=u) (b:=b.val-(a+1)) (x:=f) (mark:=defer)
      (F:=fun l o v => if domain (b.val-(a+1)+1) v then roll u b Y a l o v else 0)
      (G:=fun l o v => if domain (b.val-(a+1)+1) v then roll u b Y' a l o v else 0)
    intro l o v
    split
    · rename_i e
      apply ih (by omega)
      rw [show b.val-a=b.val-(a+1)+1 by omega]
      exact e
    exact le_rfl

def limited (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) :=
  let Y := endFee u k z d C
  clipped u 7 Y k z (maximum 7 Y)

theorem limitedBound (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) :
    Witness.maskedRaw u d (costRows u C) ≤ limited u k z d C := by
  apply le_trans _ (clippedBound k hz hu hq 7 (endFee u k z d C))
  unfold Witness.maskedRaw normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rollCompare (b:=7) (fun _ h x i => exitCompare hu h k hz d C x i) _ le_rfl
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms limitedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
