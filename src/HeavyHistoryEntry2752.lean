import HeavyHistoryCost2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable (v : Data) (k : Fin 3) (j : ℕ) (z : Fin 11) (l : Entry)
  (f a : Option (Fin 4)) (b : Read.Word)

theorem sum_valid (ok : valid v k z l f) :
    (∑ x, fee v k j z l f a b x) =
      ∑ M, (physicalWords (strict z)
        (starts (inputs v k z) l.fromState.1.val l.count.val f) b l.toState.1.val M : ℚ) *
          toll v j z l a M := by
  rw [Fintype.sum_prod_type,← by_mask]
  refine sum_congr rfl fun y _ => ?_
  simp only [fee,ok,true_and]
  rw [← sum_filter]
  have eq : (univ.filter fun x => x ∈ pool v k z l f b) = pool v k z l f b := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
  rw [eq] <;> rfl

theorem entry :
    (∑ x, fee v k j z l f a b x * (block v k z l f).cost) =
      bill (exactData v) k j z l f a := by
  rw [← sum_mul,exact_bill v k j z l f a b,raw]
  dsimp only
  by_cases ok : valid v k z l f
  · unfold valid at ok
    rw [if_pos ok,sum_valid v k j z l f a b ok,volume_eq,sum_mul]
    refine sum_congr rfl fun M _ => ?_
    ring
  have bad := ok
  unfold valid at bad
  rw [if_neg bad]
  simp only [fee,ok,false_and,if_false,sum_const_zero,zero_mul]

#print axioms sum_valid
#print axioms entry
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
