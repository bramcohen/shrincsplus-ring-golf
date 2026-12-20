import Uniform2754HighSourceOrderedEventOrdMaskCalcExpand
import Uniform2754HighSourceOrderedEventOrdMultiSlices

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (p : Phase) (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

def fullPay (l : List Outcome) : ℚ :=
  (∏ i, bitPrice p fee i (collected paid l i)) * tail (min 16 (n + companions l))

theorem full_none : fullPay none paid fee tail n = groupPay paid fee tail n := by
  funext l
  unfold fullPay groupPay
  apply congrArg (· * tail (min 16 (n + companions l)))
  apply prod_congr rfl
  intro i _
  simp [bitPrice]

theorem full_front (d : Fin 4) :
    fullPay (some d) paid fee tail n = frontGroup paid fee tail n d := by
  funext l
  unfold frontGroup
  split
  next h =>
    unfold fullPay
    rw [prod_eq_zero (mem_univ d) (by simp [bitPrice,h]),zero_mul]
  next h =>
    unfold fullPay groupPay
    apply congrArg (· * tail (min 16 (n + companions l)))
    apply prod_congr rfl
    intro i _
    by_cases e : d = i
    · subst i
      simp [bitPrice,h]
    simp [bitPrice,e]

theorem full_expand (l : List Outcome) :
    fullPay p paid fee tail n l =
      ∑ S : Res, (through S 4 (collected (fun _ => false) l) * tail (min 16 (n+companions l))) *
        multiplier p paid fee S := by
  have he : ∀ i, collected paid l i = (paid i || collected (fun _ => false) l i) := by
    intro i
    simp [collected]
  unfold fullPay
  rw [show (∏ i, bitPrice p fee i (collected paid l i)) =
      ∏ i, bitPrice p fee i (paid i || collected (fun _ => false) l i) from
        prod_congr rfl (fun i _ => by rw [he i]),expand_bits,sum_mul]
  apply sum_congr rfl
  intro S _
  ring

#print axioms full_expand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
