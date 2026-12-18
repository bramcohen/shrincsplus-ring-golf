import Alias29ContactsPairGatherRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10800
def unrestricted (b : ℕ) : Quad := fun _ => cap b+1
theorem highQuad (b : ℕ) : ∀ i,unrestricted b i≤cap b+1 := fun _ => le_rfl

theorem rankBase (b : ℕ) : cnt b (cap b+1) (cap b+1) (cap b+1) (cap b+1) = radix b := by
  simpa [spanCount,selected] using noSpan b (unrestricted b)

variable (u b : ℕ) (v : Bool) (R : ℕ)
def vacantSize (i : Fin 4) :=
  (if v then 0 else 32) +
    (if i.val=0 then 30+2*R else if i.val=1 then 28+4*R else
      if i.val=2 then 24+8*R else 16+16*R)

theorem slotBase (i : Fin 4) :
    slotDigits b v (unrestricted b) R i = radix b*vacantSize v R i := by
  rw [offAmountEq b v _ R (highQuad b)]
  have r : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i;decide
  rcases r with rfl|rfl|rfl|rfl <;>
    first | rw [offerEq0] | rw [offerEq1] | rw [offerEq2] | rw [offerEq3]
  all_goals cases v <;>
    norm_num [unrestricted,offer0,offer1,offer2,offer3,vacantSize,rankBase] <;> ring

theorem centerBase :
    openBooth u b (fun _ => false) .centered none v R none = 15+R := by
  apply Nat.eq_of_mul_eq_mul_left (limits b).1
  rw [←vacantBooth,centerDigitsEq b _ R u v (fun _ => le_rfl),centerEq]
  simp only [center,le_refl,if_true,rankBase]
  ring

def unitSlot (i : Fin 4) := if i.val<starts u b then 0 else vacantSize v R i
def unitBand (s : Bool) :=
  if s then unitSlot u b v R 2 + unitSlot u b v R 3
  else unitSlot u b v R 0 + unitSlot u b v R 1

theorem bandBase (s : Bool) : openBand u b v R s = unitBand u b v R s := by
  have j (i : Fin 4) : selectedDigit u b v (unrestricted b) R i = radix b*unitSlot u b v R i := by
    simp only [selectedDigit,slotBase,unitSlot,mul_ite,mul_zero]
  apply Nat.eq_of_mul_eq_mul_left (limits b).1
  rw [openBand,←vacantBooth,bandDigitsEq]
  change bandDigits u b v (unrestricted b) R s = _
  cases s <;> simp only [bandDigits,unitBand,if_true,Bool.false_eq_true,if_false,j,mul_add]
#print axioms bandBase
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
