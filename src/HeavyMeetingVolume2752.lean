import HeavyMeetingOrders2752
import HeavyContactSum2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
variable (f : Option (Fin 4)) (F : Finset (Fin q))

def blockData (slots : ℕ) : Contact.Block :=
  ⟨number k a r z.val,arrived k a r z,f.isSome,slots,radix z.val⟩

theorem slot_count (h : Forced k a r z f F) :
    Fintype.card (Slots k a r z f) = number k a r z.val + arrived k a r z := by
  apply positions_card
  rw [← h.size]
  exact card_le_card (Forced.sub k a r z f F h)

theorem term_eq (slots : ℕ) (h : Forced k a r z f F)
    (y : Slots k a r z f → Draw (Ranked z)) (P : ℚ) :
    share (targetBits r z) y * P / ((arrived k a r z - compulsory f).factorial : ℚ) /
        (radix z.val : ℚ)^(number k a r z.val + arrived k a r z + 1) =
      2^readTotal (targetBits r z) y * (blockData k a r z f slots).volume * P := by
  have cf : f.isSome.toNat = compulsory f := by cases f <;> rfl
  rw [share,slot_count k a r z f F h]
  simp only [Contact.Block.volume,Contact.Block.extra,Contact.Block.runs,blockData,cf]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms slot_count
#print axioms term_eq
end Meeting
end
end Uniform2752.Heavy.Middle
