import Uniform2754HighSourceOrderedEventOrdPackHistogram
import Uniform2754HighSourceOrderedEventOrdPackCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
open _root_.Alias29.FastRows

theorem acc_sum (f : ℕ → ℕ) (n : ℕ) : _root_.Alias29.FastRows.acc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [_root_.Alias29.FastRows.acc]
  | succ n ih => rw [_root_.Alias29.FastRows.acc,ih,sum_range_succ]

variable (labels L N : ℕ) (hl : 0 < L)

def slots (hl : 0 < L) (i : Fin N) : Fin L :=
  ⟨slot labels L i.val,Nat.mod_lt _ hl⟩

include hl in
theorem census_eq :
    census labels L N = histogram (slots labels L N hl) 4096 := by
  rw [census,acc_sum,←Fin.sum_univ_eq_sum_range]
  rfl

include hl in
theorem grouped_eq (hN : N < 4096) (book m n B : ℕ) :
    grouped (census labels L N) book L m n B =
      ∑ i : Fin N, term book (slot labels L i.val) m n B := by
  rw [grouped,acc_sum,census_eq labels L N hl]
  refine Eq.trans ?_ (frequency_sum (slots labels L N hl) (fun j => term book j m n B))
  apply sum_congr rfl
  intro j hj
  rw [copies,Nat.shiftRight_eq_div_pow,pow_mul]
  exact congrArg (fun c => c * term book j m n B)
    (histogram_read _ 4096 hN j (mem_range.mp hj))

#print axioms grouped_eq
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
