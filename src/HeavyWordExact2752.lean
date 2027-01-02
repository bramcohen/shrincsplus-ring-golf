import HeavyWordBill2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

def exactData (v : Data) : Data := {v with enhanced := false}

variable (v : Data) (k : Fin 3) (j : ℕ) (z : Fin 11) (l : Entry) (f a : Option (Fin 4))

theorem exact_bill (b : Read.Word) :
    bill (exactData v) k j z l f a = raw v k j z l f a b := by
  let u := inputs v k z
  let c := l.fromState.1.val
  let h := l.toState.1.val
  let m := l.count.val
  by_cases ok : Words.legal u c h m f
  · have o : Words.legal (inputs (exactData v) k z) c h m f := ok
    rw [bill,raw]
    dsimp only
    rw [if_pos ok]
    apply sum_congr rfl
    intro M _
    rw [Words.pay,if_pos o,Words.wordPrice,
      Words.exact_eq (Words.strict z) _ b,Words.positions_card _ _ _ ok.1]
    rfl
  · have o : ¬ Words.legal (inputs (exactData v) k z) c h m f := ok
    rw [bill,raw]
    dsimp only
    rw [if_neg ok]
    apply sum_eq_zero
    intro M _
    rw [Words.pay,if_neg o,zero_mul]

theorem exact_le : bill (exactData v) k j z l f a ≤ bill v k j z l f a := by
  rw [exact_bill v k j z l f a (fun _ => false)]
  exact raw_bound ..

theorem modified_le : modified (exactData v) k j z l ≤ modified v k j z l := by
  apply sum_le_sum
  intro i _
  exact add_le_add
    (mul_le_mul_of_nonneg_left (exact_le v k j z l none (some i)) (free_nn v _ _))
    (mul_le_mul_of_nonneg_left (exact_le v k j z l (some i) none) (force_nn v _ _))

#print axioms exact_bill
#print axioms exact_le
#print axioms modified_le
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
