import Uniform2754HighSourceOrderedEventOrdPackOverflow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.PairData
variable {P : PairData} {k : Fin 3} {a : ℕ} {p : Phase} {S : Res} {w : Days → ℚ}

theorem pay_eq (hf : Fits P k a p S w) (h : 15 ≤ P.m+P.n) (F : ℕ → ℚ) :
    winPay k a p S P.m P.n w w F = P.pay F := by
  let t := convEntry (winWeight k a p S w true P.m) (winWeight k a p S w false P.n)
  let D : ℚ := (P.D : ℚ)^(P.m+P.n)
  have he : ∀ i ∈ range 16, t i = (P.slot i : ℚ)/D := by
    intro i hi
    exact free_eq P k a p S w hf i (by have := mem_range.mp hi; omega)
  have h1 : ∑ i ∈ range 16, t i = (∑ i ∈ range 16, (P.slot i : ℚ))/D := by
    rw [sum_div]
    exact sum_congr rfl he
  have h2 : ∑ i ∈ range 16, t i * F i = (∑ i ∈ range 16, (P.slot i : ℚ)*F i)/D := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    rw [he i hi,div_mul_eq_mul_div]
  unfold winPay
  rw [total_eq hf]
  change (∑ i ∈ range (16+1), t i * F i) +
      ((P.total : ℚ)/D - ∑ i ∈ range (16+1), t i) * F 16 = _
  rw [sum_range_succ (n := 16),sum_range_succ (n := 16),h1,h2,pay]
  unfold D
  ring

#print axioms pay_eq
end Packed.PairData
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
